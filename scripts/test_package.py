#!/usr/bin/env python3
# Tests for scripts/package.py (B5), on the binary make muro-beam links.
# scripts/test_runner.py calls main() at the end of its run, so the
# image runner job covers this file. It checks that
#   - build writes a named, checksummed, reproducible archive,
#   - verify accepts it and refuses a changed checksum, a missing
#     checksum, a non-hex checksum, a directory stand-in for a
#     required file, and a symlink member,
#   - the extracted binary and the installed binary print what the
#     in-tree binary prints, on the shipped example images,
#   - install writes under DESTDIR/PREFIX and uninstall removes every
#     file the MANIFEST recorded, even if the source tree changed,
#   - a missing MANIFEST is a clean uninstall refusal,
#   - make install and make uninstall work with a space in PREFIX,
#   - a leading v is stripped from the default version,
#   - a bad version, a relative prefix, and a missing binary are refused,
#   - build and install refuse a binary whose --version is not the
#     version they write, and the extracted and installed binaries
#     print the version in BUILD-INFO.

import contextlib
import copy
import hashlib
import io
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PKG = os.path.join(ROOT, "scripts", "package.py")
BIN = os.path.join(ROOT, "muro-beam")
# What the in-tree binary reports for --version; set in main().
# build and install refuse any other version for this binary.
VERSION = None
EPOCH = "1700000000"
DOC = os.path.join("share", "doc", "muro-beam")
# Images whose output the tests compare. suc and plus are pure
# (format 1 and 2). out-plus prints a console line (format 3).
IMAGES = ["suc.mbi", "plus.mbi", "out-plus.mbi"]


def fail(msg):
    print("test_package: " + msg, file=sys.stderr)
    sys.exit(1)


def pkg(args, check=True):
    env = dict(os.environ, SOURCE_DATE_EPOCH=EPOCH)
    p = subprocess.run(
        [sys.executable, PKG] + args,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        env=env,
    )
    out, err = p.stdout.decode(), p.stderr.decode()
    if check and p.returncode != 0:
        fail(" ".join(args) + ": exit " + str(p.returncode) + " " + err)
    return p.returncode, out, err


def run_bin(binary, image):
    p = subprocess.run(
        [binary, image], stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=60
    )
    return p.returncode, p.stdout, p.stderr


def binary_version(binary):
    p = subprocess.run(
        [binary, "--version"], stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=60
    )
    out = p.stdout.decode()
    if p.returncode != 0 or p.stderr or not re.match(r"^muro-beam [^\s]+\n$", out):
        fail(binary + " --version: " + repr((p.returncode, out, p.stderr)))
    return out[len("muro-beam "):-1]


def tree(root):
    out = []
    for dirpath, _, filenames in os.walk(root):
        for fn in filenames:
            out.append(os.path.relpath(os.path.join(dirpath, fn), root))
    return sorted(out)


def same_output(binary, base, where):
    for name in IMAGES:
        want = run_bin(BIN, os.path.join(ROOT, "examples", "images", name))
        got = run_bin(binary, os.path.join(base, "examples", "images", name))
        if want[0] != 0 or got != want:
            fail(where + " " + name + ": " + repr((got, want)))


def write_checksum(path, text=None):
    if text is None:
        h = hashlib.sha256()
        with open(path, "rb") as f:
            for chunk in iter(lambda: f.read(1 << 20), b""):
                h.update(chunk)
        text = h.hexdigest() + "  " + os.path.basename(path) + "\n"
    with open(path + ".sha256", "w") as f:
        f.write(text)


def rewrite_archive(src, dest, tweak):
    items = []
    with tarfile.open(src, "r:gz") as tar:
        for m in tar.getmembers():
            f = tar.extractfile(m)
            items.append((m, f.read() if f is not None else None))
    items = tweak(items)
    with tarfile.open(dest, "w:gz") as tar:
        for m, data in items:
            if data is None:
                m.size = 0
                tar.addfile(m)
            else:
                m.size = len(data)
                tar.addfile(m, io.BytesIO(data))
    write_checksum(dest)
    return dest


def replace_with_dir(items, suffix):
    out = []
    found = False
    for m, data in items:
        if m.name.endswith("/" + suffix):
            d = copy.copy(m)
            d.type = tarfile.DIRTYPE
            d.linkname = ""
            d.size = 0
            d.mode = 0o755
            out.append((d, None))
            found = True
        else:
            out.append((m, data))
    if not found:
        fail("archive lacks " + suffix)
    return out


def add_symlink(items):
    top = items[0][0].name.split("/")[0]
    s = tarfile.TarInfo(top + "/" + DOC + "/link")
    s.type = tarfile.SYMTYPE
    s.linkname = "README.md"
    s.mode = 0o644
    s.mtime = int(EPOCH)
    return items + [(s, None)]


def verify_refuses(archive, needle, where):
    code, _, err = pkg(["verify", archive], check=False)
    if code == 0 or "AttributeError" in err or needle not in err:
        fail(where + ": " + repr((code, err)))


def make_cmd(args):
    p = subprocess.run(
        ["make", "-C", ROOT, "--assume-old=muro-beam"] + args,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        env=dict(os.environ, SOURCE_DATE_EPOCH=EPOCH),
    )
    out, err = p.stdout.decode(), p.stderr.decode()
    if p.returncode != 0:
        fail("make " + " ".join(args) + ": exit " + str(p.returncode) + " " + err)
    return out, err


def main():
    global VERSION
    if not os.path.isfile(BIN):
        fail("missing " + BIN + " (run make muro-beam first)")
    VERSION = binary_version(BIN)
    tmp = tempfile.mkdtemp(prefix="muro-beam-package-")
    try:
        check(tmp)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    print("package ok")
    return 0


def check(tmp):
    sys.path.insert(0, os.path.join(ROOT, "scripts"))
    import package as package_mod

    # PREFIX=/ must not treat "//" as the containment prefix.
    got = package_mod.installed_path("/", "bin/muro-beam")
    if os.path.abspath(got) != os.path.abspath("/bin/muro-beam"):
        fail("installed_path(/, bin/muro-beam) -> " + repr(got))
    for bad in ("../etc/passwd", "/etc/passwd"):
        try:
            with contextlib.redirect_stderr(io.StringIO()):
                package_mod.installed_path("/", bad)
        except SystemExit:
            pass
        else:
            fail("installed_path accepted " + bad + " under /")
    print("ok installed_path at /")

    out1 = os.path.join(tmp, "out1")
    out2 = os.path.join(tmp, "out2")
    _, stdout, _ = pkg(["build", "--version", VERSION, "--out", out1])
    path = stdout.splitlines()[0]
    base = os.path.basename(path)
    top = base[: -len(".tar.gz")]
    if not base.startswith("muro-beam-" + VERSION + "-") or not base.endswith(".tar.gz"):
        fail("archive name " + base)
    if sorted(os.listdir(out1)) != [base, base + ".sha256"]:
        fail("build wrote " + repr(os.listdir(out1)))
    print("ok build " + base)

    pkg(["build", "--version", VERSION, "--out", out2])
    with open(path, "rb") as a, open(os.path.join(out2, base), "rb") as b:
        if a.read() != b.read():
            fail("two builds differ")
    print("ok reproducible")

    pkg(["verify", path])
    print("ok verify")

    with tarfile.open(path, "r:gz") as tar:
        members = tar.getmembers()
        if any(m.uid or m.gid or m.mtime != int(EPOCH) for m in members):
            fail("archive carries an owner or a time")
        if not all(m.name == top or m.name.startswith(top + "/") for m in members):
            fail("a member is outside " + top)
        try:
            tar.extractall(os.path.join(tmp, "x"), filter="data")
        except TypeError:
            tar.extractall(os.path.join(tmp, "x"))
    root = os.path.join(tmp, "x", top)
    doc = os.path.join(root, DOC)
    for rel in ("README.md", "LICENSE", "BUILD-INFO", "MANIFEST", "docs/INSTALL.md",
                "docs/DESIGN.md", "docs/IMAGE.md", "docs/RUNTIME-BOOK.md"):
        if not os.path.isfile(os.path.join(doc, rel)):
            fail("archive lacks " + rel)
    with open(os.path.join(doc, "BUILD-INFO")) as f:
        info = f.read()
    if not info.startswith("version: " + VERSION + "\ncommit: ") or "\nplatform: " not in info:
        fail("BUILD-INFO " + repr(info))
    with open(os.path.join(doc, "MANIFEST")) as f:
        listed = f.read().splitlines()
    if listed != tree(root):
        fail("MANIFEST does not match the extracted tree")
    src = sorted(os.listdir(os.path.join(ROOT, "examples", "images")))
    if sorted(os.listdir(os.path.join(doc, "examples", "images"))) != src:
        fail("archive examples differ from examples/images")
    same_output(os.path.join(root, "bin", "muro-beam"), doc, "extracted")
    if binary_version(os.path.join(root, "bin", "muro-beam")) != VERSION:
        fail("extracted binary does not report " + VERSION)
    print("ok extracted binary")

    # A changed archive or checksum is refused.
    bad = os.path.join(tmp, "bad")
    os.makedirs(bad)
    shutil.copy(path, bad)
    shutil.copy(path + ".sha256", bad)
    with open(os.path.join(bad, base), "ab") as f:
        f.write(b"x")
    code, _, err = pkg(["verify", os.path.join(bad, base)], check=False)
    if code == 0 or "checksum mismatch" not in err:
        fail("verify accepted a changed archive: " + repr((code, err)))
    os.remove(os.path.join(bad, base + ".sha256"))
    code, _, err = pkg(["verify", os.path.join(bad, base)], check=False)
    if code == 0 or "missing" not in err:
        fail("verify accepted a missing checksum: " + repr((code, err)))
    print("ok verify refuses")

    # A non-hex checksum line is refused before a comparison.
    hexbad = os.path.join(tmp, "hexbad", base)
    os.makedirs(os.path.dirname(hexbad))
    shutil.copy(path, hexbad)
    write_checksum(hexbad, text="not-a-digest  " + base + "\n")
    verify_refuses(hexbad, "hex digest", "non-hex checksum")
    print("ok non-hex checksum")

    # Directory stand-ins and a symlink member fail cleanly.
    for suffix, label in (
        ("bin/muro-beam", "binary directory"),
        ("share/doc/muro-beam/BUILD-INFO", "BUILD-INFO directory"),
    ):
        dest = os.path.join(tmp, label.replace(" ", "-"), base)
        os.makedirs(os.path.dirname(dest))
        rewrite_archive(path, dest, lambda items, s=suffix: replace_with_dir(items, s))
        verify_refuses(dest, "is not a regular file", label)
    link = os.path.join(tmp, "symlink", base)
    os.makedirs(os.path.dirname(link))
    rewrite_archive(path, link, add_symlink)
    verify_refuses(link, "is not a file or directory", "symlink member")
    print("ok verify member types")

    # install, then uninstall: the tree matches the archive and goes away.
    dest = os.path.join(tmp, "dest")
    prefix = os.path.join(os.sep, "opt", "mb")
    pkg(["install", "--prefix", prefix, "--destdir", dest, "--version", VERSION])
    inst = os.path.join(dest, "opt", "mb")
    if tree(inst) != tree(root):
        fail("install tree differs from the archive tree")
    if not os.access(os.path.join(inst, "bin", "muro-beam"), os.X_OK):
        fail("installed binary is not executable")
    same_output(os.path.join(inst, "bin", "muro-beam"), os.path.join(inst, DOC), "installed")
    if binary_version(os.path.join(inst, "bin", "muro-beam")) != VERSION:
        fail("installed binary does not report " + VERSION)
    keep = os.path.join(inst, "share", "other.txt")
    with open(keep, "w") as f:
        f.write("not ours\n")
    pkg(["uninstall", "--prefix", prefix, "--destdir", dest])
    if tree(inst) != [os.path.join("share", "other.txt")]:
        fail("uninstall left " + repr(tree(inst)))
    if os.path.exists(os.path.join(inst, DOC)):
        fail("uninstall left the doc directory")
    print("ok install and uninstall")

    # Uninstall uses the MANIFEST written at install, not the source tree.
    dest2 = os.path.join(tmp, "dest2")
    prefix2 = os.path.join(os.sep, "opt", "mb2")
    pkg(["install", "--prefix", prefix2, "--destdir", dest2, "--version", VERSION])
    inst2 = os.path.join(dest2, "opt", "mb2")
    img = os.path.join(ROOT, "examples", "images")
    hidden = os.path.join(tmp, "suc.mbi")
    dummy = os.path.join(img, "pkg-test-dummy.mbi")
    try:
        shutil.move(os.path.join(img, "suc.mbi"), hidden)
        with open(dummy, "w") as f:
            f.write("dummy\n")
        pkg(["uninstall", "--prefix", prefix2, "--destdir", dest2])
    finally:
        if os.path.isfile(hidden) and not os.path.isfile(os.path.join(img, "suc.mbi")):
            shutil.move(hidden, os.path.join(img, "suc.mbi"))
        if os.path.isfile(dummy):
            os.remove(dummy)
    if tree(inst2):
        fail("uninstall missed files recorded at install: " + repr(tree(inst2)))
    if not os.path.isfile(os.path.join(img, "suc.mbi")):
        fail("test left suc.mbi missing")
    print("ok uninstall uses the install manifest")

    # A missing MANIFEST is a clean refusal; nothing is deleted.
    dest3 = os.path.join(tmp, "dest3")
    prefix3 = os.path.join(os.sep, "opt", "mb3")
    pkg(["install", "--prefix", prefix3, "--destdir", dest3, "--version", VERSION])
    inst3 = os.path.join(dest3, "opt", "mb3")
    os.remove(os.path.join(inst3, DOC, "MANIFEST"))
    code, _, err = pkg(["uninstall", "--prefix", prefix3, "--destdir", dest3], check=False)
    if code == 0 or "no MANIFEST" not in err or "AttributeError" in err:
        fail("uninstall without a MANIFEST: " + repr((code, err)))
    if not os.path.isfile(os.path.join(inst3, "bin", "muro-beam")):
        fail("uninstall without a MANIFEST deleted files")
    print("ok missing manifest")

    # make install / uninstall with a space in PREFIX.
    space_dest = os.path.join(tmp, "space dest")
    space_prefix = os.path.join(os.sep, "opt", "my prefix")
    make_cmd([
        "install",
        "PREFIX=" + space_prefix,
        "DESTDIR=" + space_dest,
        "VERSION=" + VERSION,
    ])
    inst_space = os.path.join(space_dest, "opt", "my prefix")
    if not os.path.isfile(os.path.join(inst_space, "bin", "muro-beam")):
        fail("make install with a space in PREFIX wrote no binary")
    if tree(inst_space) != tree(root):
        fail("make install with a space in PREFIX differs from the archive")
    make_cmd(["uninstall", "PREFIX=" + space_prefix, "DESTDIR=" + space_dest])
    if tree(inst_space) or os.path.exists(os.path.join(inst_space, DOC)):
        fail("make uninstall left files with a space in PREFIX: " + repr(tree(inst_space)))
    print("ok make install with a space in PREFIX")

    # PREFIX=/ under a DESTDIR: uninstall must accept /bin/muro-beam
    # and prune empty dirs under the staged root.
    dest_root = os.path.join(tmp, "rootfs")
    pkg(["install", "--prefix", "/", "--destdir", dest_root, "--version", VERSION])
    if not os.path.isfile(os.path.join(dest_root, "bin", "muro-beam")):
        fail("install PREFIX=/ wrote no binary")
    if tree(dest_root) != tree(root):
        fail("install PREFIX=/ differs from the archive")
    pkg(["uninstall", "--prefix", "/", "--destdir", dest_root])
    if tree(dest_root):
        fail("uninstall PREFIX=/ left " + repr(tree(dest_root)))
    print("ok install and uninstall PREFIX=/")

    # Leading v is stripped from git describe. CI checkouts may have
    # no tags, so the strip is checked on fixed strings; the untagged
    # default is still a legal archive name.
    cases = {
        "v0": "0",
        "v0-119-gff931e9": "0-119-gff931e9",
        "v1.2.3": "1.2.3",
        "0.1.0": "0.1.0",
        "a0d0917": "a0d0917",
        "v-odd": "v-odd",
    }
    for src, want in cases.items():
        got = package_mod.version_from_describe(src)
        if got != want:
            fail("version_from_describe " + src + " -> " + got + " != " + want)
    desc = package_mod.git("describe", "--tags", "--always", "--dirty")
    ver = package_mod.default_version()
    if ver != package_mod.version_from_describe(desc or ""):
        fail("default_version mismatch: " + repr((desc, ver)))
    if desc and re.match(r"^v[0-9]", desc) and ver.startswith("v"):
        fail("default_version did not strip a leading v: " + repr((desc, ver)))
    outv = os.path.join(tmp, "outv")
    _, stdout, _ = pkg(["build", "--out", outv])
    built = os.path.basename(stdout.splitlines()[0])
    if not built.startswith("muro-beam-" + ver + "-"):
        fail("build used the wrong default version: " + built + " vs " + ver)
    if desc and re.match(r"^v[0-9]", desc) and built.startswith("muro-beam-v"):
        fail("build used an unstripped version: " + built)
    print("ok leading-v version")

    # Refusals.
    code, _, err = pkg(["build", "--version", "bad/version", "--out", out1], check=False)
    if code == 0 or "bad version" not in err:
        fail("bad version: " + repr((code, err)))
    code, _, err = pkg(["install", "--prefix", "rel", "--version", VERSION], check=False)
    if code == 0 or "absolute" not in err:
        fail("relative prefix: " + repr((code, err)))
    code, _, err = pkg(["build", "--version", VERSION, "--out", out1,
                        "--binary", os.path.join(tmp, "nope")], check=False)
    if code == 0 or "missing" not in err:
        fail("missing binary: " + repr((code, err)))
    junk = os.path.join(tmp, "junk")
    with open(junk, "w") as f:
        f.write("#!/bin/sh\n")
    code, _, err = pkg(["build", "--version", VERSION, "--out", out1, "--binary", junk],
                       check=False)
    if code == 0 or "not an ELF or Mach-O" not in err:
        fail("script as binary: " + repr((code, err)))
    print("ok refusals")

    # The binary reports VERSION. Another version is refused before
    # anything is written, for build and for install.
    other = VERSION + ".other"
    out3 = os.path.join(tmp, "out3")
    code, _, err = pkg(["build", "--version", other, "--out", out3], check=False)
    if code == 0 or "reports" not in err or "VERSION=" + other not in err:
        fail("build with another version: " + repr((code, err)))
    if os.path.exists(out3):
        fail("build with another version wrote " + out3)
    dest4 = os.path.join(tmp, "dest4")
    code, _, err = pkg(["install", "--prefix", "/opt/mb4", "--destdir", dest4,
                        "--version", other], check=False)
    if code == 0 or "reports" not in err:
        fail("install with another version: " + repr((code, err)))
    if os.path.exists(dest4):
        fail("install with another version wrote " + dest4)
    # An executable that is not muro-beam is refused on its --version.
    fake = os.path.join(tmp, "fake")
    shutil.copy(os.path.realpath(sys.executable), fake)
    os.chmod(fake, 0o755)
    code, _, err = pkg(["build", "--version", VERSION, "--out", out3, "--binary", fake],
                       check=False)
    if code == 0 or "reports" not in err:
        fail("foreign executable: " + repr((code, err)))
    print("ok version refusals")


if __name__ == "__main__":
    sys.exit(main())
