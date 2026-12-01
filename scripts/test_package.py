#!/usr/bin/env python3
# Tests for scripts/package.py (B5), on the binary make muro-beam links.
# scripts/test_runner.py calls main() at the end of its run, so the
# image runner job covers this file. It checks that
#   - build writes a named, checksummed, reproducible archive,
#   - verify accepts it and refuses a changed checksum or archive,
#   - the extracted binary and the installed binary print what the
#     in-tree binary prints, on the shipped example images,
#   - install writes under DESTDIR/PREFIX and uninstall removes every
#     file it wrote, and nothing else,
#   - a bad version, a relative prefix, and a missing binary are refused.

import os
import shutil
import subprocess
import sys
import tarfile
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PKG = os.path.join(ROOT, "scripts", "package.py")
BIN = os.path.join(ROOT, "muro-beam")
VERSION = "0.0.0-test"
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


def main():
    if not os.path.isfile(BIN):
        fail("missing " + BIN + " (run make muro-beam first)")
    tmp = tempfile.mkdtemp(prefix="muro-beam-package-")
    try:
        check(tmp)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    print("package ok")
    return 0


def check(tmp):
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
    for rel in ("README.md", "LICENSE", "BUILD-INFO", "docs/INSTALL.md",
                "docs/DESIGN.md", "docs/IMAGE.md", "docs/RUNTIME-BOOK.md"):
        if not os.path.isfile(os.path.join(doc, rel)):
            fail("archive lacks " + rel)
    with open(os.path.join(doc, "BUILD-INFO")) as f:
        info = f.read()
    if not info.startswith("version: " + VERSION + "\ncommit: ") or "\nplatform: " not in info:
        fail("BUILD-INFO " + repr(info))
    src = sorted(os.listdir(os.path.join(ROOT, "examples", "images")))
    if sorted(os.listdir(os.path.join(doc, "examples", "images"))) != src:
        fail("archive examples differ from examples/images")
    same_output(os.path.join(root, "bin", "muro-beam"), doc, "extracted")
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
    keep = os.path.join(inst, "share", "other.txt")
    with open(keep, "w") as f:
        f.write("not ours\n")
    pkg(["uninstall", "--prefix", prefix, "--destdir", dest])
    if tree(inst) != [os.path.join("share", "other.txt")]:
        fail("uninstall left " + repr(tree(inst)))
    if os.path.exists(os.path.join(inst, DOC)):
        fail("uninstall left the doc directory")
    print("ok install and uninstall")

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


if __name__ == "__main__":
    sys.exit(main())
