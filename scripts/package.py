#!/usr/bin/env python3
# Package, install, and uninstall the muro-beam binary (B5).
#
#   package.py build [--version V] [--out DIR] [--binary PATH]
#   package.py verify ARCHIVE
#   package.py install --prefix P [--destdir D] [--binary PATH]
#   package.py uninstall --prefix P [--destdir D]
#
# The binary is the one scripts/build_runner.py links. This script
# does not build it. It lays out a prefix tree
#
#   bin/muro-beam
#   share/doc/muro-beam/{README.md,LICENSE,BUILD-INFO,MANIFEST}
#   share/doc/muro-beam/docs/{INSTALL,DESIGN,IMAGE,RUNTIME-BOOK}.md
#   share/doc/muro-beam/examples/images/*
#
# `install` writes that tree under DESTDIR/PREFIX. `build` writes it
# as muro-beam-<version>-<os>-<arch>.tar.gz, one top directory of the
# same name, plus a .sha256 file beside it. Extracting the archive and
# copying its top directory into a prefix is the same as `install`.
# The archive is reproducible: sorted members, owner root:root,
# modes 0755 or 0644, one fixed mtime, and a gzip header with no time.
# The mtime is SOURCE_DATE_EPOCH, or the commit time of HEAD.
# `verify` checks the checksum, the member names and types, that
# MANIFEST lists every regular file, and that the binary is an
# executable ELF or Mach-O file. `uninstall` reads that MANIFEST and
# refuses if it is missing, so it does not guess from the source tree.
# `build` and `install` run `muro-beam --version` and refuse a binary
# that does not print `muro-beam <version>` for the version they write
# into BUILD-INFO. build_runner.py fixes that line at link time, and
# `make muro-beam VERSION=V` relinks with V.

import argparse
import gzip
import hashlib
import io
import os
import platform
import re
import subprocess
import sys
import tarfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BIN = os.path.join(ROOT, "muro-beam")
DOC = "share/doc/muro-beam"
NAME = "muro-beam"
MANIFEST = DOC + "/MANIFEST"
VERSION_RE = re.compile(r"^[0-9A-Za-z][0-9A-Za-z._+-]*$")
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
INFO_KEYS = ("version", "commit", "platform")


def fail(msg):
    print("package: " + msg, file=sys.stderr)
    sys.exit(1)


def git(*args):
    try:
        out = subprocess.run(
            ["git", "-C", ROOT] + list(args),
            check=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
        )
    except (OSError, subprocess.CalledProcessError):
        return None
    return out.stdout.decode().strip()


def version_from_describe(desc):
    return desc[1:] if re.match(r"^v[0-9]", desc) else desc


def default_version():
    desc = git("describe", "--tags", "--always", "--dirty")
    if not desc:
        fail("cannot read a version from git; pass --version")
    return version_from_describe(desc)


def host_platform():
    system = platform.system().lower()
    arch = platform.machine().lower()
    arch = {"amd64": "x86_64", "arm64": "aarch64"}.get(arch, arch)
    if not system or not arch:
        fail("cannot tell the operating system or the machine")
    return system + "-" + arch


def epoch():
    env = os.environ.get("SOURCE_DATE_EPOCH")
    if env is not None:
        if not env.isdigit():
            fail("SOURCE_DATE_EPOCH is not a natural")
        return int(env)
    ct = git("log", "-1", "--format=%ct")
    if not ct or not ct.isdigit():
        fail("cannot read the commit time; set SOURCE_DATE_EPOCH")
    return int(ct)


def read_binary(path):
    if not os.path.isfile(path):
        fail("missing " + path + " (run make muro-beam first)")
    with open(path, "rb") as f:
        data = f.read()
    check_executable(data, path)
    return data


def check_reports(path, version):
    """Refuse a binary whose --version is not `muro-beam <version>`."""
    want = NAME + " " + version
    try:
        p = subprocess.run(
            [os.path.abspath(path), "--version"],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=60,
        )
    except (OSError, subprocess.SubprocessError) as e:
        fail("cannot run " + path + " --version: " + str(e))
    got = p.stdout.decode("utf-8", "replace")
    if p.returncode != 0 or got != want + "\n":
        shown = got.strip() or "exit " + str(p.returncode)
        fail(path + " reports " + repr(shown) + ", not " + repr(want)
             + "; relink with make muro-beam VERSION=" + version)


def check_executable(data, what):
    magics = (b"\x7fELF", b"\xcf\xfa\xed\xfe", b"\xce\xfa\xed\xfe", b"\xca\xfe\xba\xbe")
    if not data.startswith(magics):
        fail(what + " is not an ELF or Mach-O executable")


def tree_files(rel_dir):
    out = []
    base = os.path.join(ROOT, rel_dir)
    for dirpath, dirnames, filenames in os.walk(base):
        dirnames.sort()
        for fn in sorted(filenames):
            full = os.path.join(dirpath, fn)
            out.append(os.path.relpath(full, ROOT))
    return out


def doc_sources():
    docs = ["README.md", "LICENSE", "docs/INSTALL.md", "docs/DESIGN.md",
            "docs/IMAGE.md", "docs/RUNTIME-BOOK.md"]
    return docs + tree_files("examples/images")


def valid_rel(rel):
    if not rel or rel.startswith("/") or rel.endswith("/"):
        return False
    return all(p and p != "." and p != ".." for p in rel.split("/"))


def layout(binary, info):
    """Return [(path in the prefix tree, bytes, mode)] sorted by path."""
    files = [("bin/" + NAME, read_binary(binary), 0o755)]
    check_reports(binary, info["version"])
    for rel in doc_sources():
        with open(os.path.join(ROOT, rel), "rb") as f:
            files.append((DOC + "/" + rel, f.read(), 0o644))
    text = "".join(k + ": " + info[k] + "\n" for k in INFO_KEYS)
    files.append((DOC + "/BUILD-INFO", text.encode(), 0o644))
    names = sorted([rel for rel, _, _ in files] + [MANIFEST])
    files.append((MANIFEST, "".join(n + "\n" for n in names).encode(), 0o644))
    files.sort(key=lambda t: t[0])
    return files


def make_info(version):
    if not VERSION_RE.match(version):
        fail("bad version " + repr(version))
    commit = git("rev-parse", "HEAD") or "unknown"
    return {"version": version, "commit": commit, "platform": host_platform()}


def write_tree(dest, files):
    for rel, data, mode in files:
        path = os.path.join(dest, *rel.split("/"))
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "wb") as f:
            f.write(data)
        os.chmod(path, mode)


def archive_name(info):
    return NAME + "-" + info["version"] + "-" + info["platform"]


def build_archive(files, info, out_dir, mtime):
    top = archive_name(info)
    os.makedirs(out_dir, exist_ok=True)
    path = os.path.join(out_dir, top + ".tar.gz")
    raw = io.BytesIO()
    with tarfile.open(fileobj=raw, mode="w", format=tarfile.PAX_FORMAT) as tar:
        dirs = {top}
        for rel, _, _ in files:
            parts = rel.split("/")[:-1]
            for i in range(1, len(parts) + 1):
                dirs.add(top + "/" + "/".join(parts[:i]))
        entries = [(d, None, 0o755) for d in dirs]
        entries += [(top + "/" + rel, data, mode) for rel, data, mode in files]
        for name, data, mode in sorted(entries, key=lambda t: t[0]):
            ti = tarfile.TarInfo(name)
            ti.mtime = mtime
            ti.mode = mode
            ti.uid = ti.gid = 0
            ti.uname = ti.gname = "root"
            if data is None:
                ti.type = tarfile.DIRTYPE
                tar.addfile(ti)
            else:
                ti.size = len(data)
                tar.addfile(ti, io.BytesIO(data))
    with open(path, "wb") as f:
        with gzip.GzipFile(filename="", mode="wb", fileobj=f, mtime=0, compresslevel=9) as gz:
            gz.write(raw.getvalue())
    digest = sha256_file(path)
    with open(path + ".sha256", "w") as f:
        f.write(digest + "  " + os.path.basename(path) + "\n")
    return path, digest


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def require_file(tar, name):
    try:
        member = tar.getmember(name)
    except KeyError:
        fail("archive lacks " + name)
    if not member.isfile():
        fail(name + " is not a regular file")
    return member


def cmd_build(args):
    version = args.version or default_version()
    info = make_info(version)
    files = layout(args.binary, info)
    path, digest = build_archive(files, info, args.out, epoch())
    print(path)
    print(digest + "  " + os.path.basename(path))
    return 0


def cmd_verify(args):
    path = args.archive
    base = os.path.basename(path)
    if not base.endswith(".tar.gz") or not base.startswith(NAME + "-"):
        fail("not a muro-beam archive name: " + base)
    top = base[: -len(".tar.gz")]
    try:
        with open(path + ".sha256") as f:
            line = f.read()
    except OSError:
        fail("missing " + path + ".sha256")
    want = line.split()
    if len(want) != 2 or want[1] != base:
        fail("checksum mismatch for " + base)
    if not SHA256_RE.match(want[0]):
        fail("checksum is not a SHA-256 hex digest")
    if sha256_file(path) != want[0]:
        fail("checksum mismatch for " + base)
    with tarfile.open(path, "r:gz") as tar:
        members = tar.getmembers()
        regular = []
        for m in members:
            if not (m.isfile() or m.isdir()):
                fail("member " + m.name + " is not a file or directory")
            parts = m.name.split("/")
            if m.name.startswith("/") or ".." in parts or parts[0] != top:
                fail("member " + m.name + " is outside " + top)
            if m.isfile():
                regular.append(m.name[len(top) + 1 :])
        info_member = top + "/" + DOC + "/BUILD-INFO"
        manifest_member = top + "/" + MANIFEST
        need = [
            top + "/bin/" + NAME,
            info_member,
            manifest_member,
            top + "/" + DOC + "/README.md",
            top + "/" + DOC + "/LICENSE",
            top + "/" + DOC + "/docs/INSTALL.md",
        ]
        for n in need:
            require_file(tar, n)
        info = dict(
            ln.split(": ", 1)
            for ln in tar.extractfile(info_member).read().decode().splitlines()
        )
        if tuple(info) != INFO_KEYS or archive_name(info) != top:
            fail("BUILD-INFO does not match the archive name")
        binary = tar.getmember(top + "/bin/" + NAME)
        if binary.mode & 0o111 != 0o111:
            fail("bin/" + NAME + " is not executable")
        check_executable(tar.extractfile(binary).read(), "bin/" + NAME)
        listed = tar.extractfile(manifest_member).read().decode()
        if listed != "".join(n + "\n" for n in sorted(regular)):
            fail("MANIFEST does not match the archive's files")
        for rel in listed.splitlines():
            if not valid_rel(rel):
                fail("MANIFEST path is not a relative file: " + rel)
    print("ok " + base)
    return 0


def prefix_root(args):
    prefix = args.prefix
    if not os.path.isabs(prefix):
        fail("--prefix must be absolute")
    if not args.destdir:
        return prefix
    return os.path.join(args.destdir, prefix.lstrip("/"))


def cmd_install(args):
    info = make_info(args.version or default_version())
    files = layout(args.binary, info)
    root = prefix_root(args)
    write_tree(root, files)
    print("installed " + os.path.join(root, "bin", NAME))
    return 0


def read_manifest(root):
    path = os.path.join(root, *MANIFEST.split("/"))
    if not os.path.isfile(path):
        fail("no MANIFEST under " + root + "; cannot uninstall")
    with open(path) as f:
        text = f.read()
    rels = text.splitlines()
    if not rels or text != "".join(r + "\n" for r in rels):
        fail("MANIFEST is not a list of paths")
    for rel in rels:
        if not valid_rel(rel):
            fail("MANIFEST path is not a relative file: " + rel)
    return rels


def under_root(root, path):
    """True if path is a strict descendant of root. Both must be absolute."""
    if path == root:
        return False
    try:
        return os.path.commonpath([root, path]) == root
    except ValueError:
        return False


def installed_path(root, rel):
    if not valid_rel(rel):
        fail("MANIFEST path is not a relative file: " + rel)
    path = os.path.join(root, *rel.split("/"))
    norm_root = os.path.abspath(root)
    norm_path = os.path.abspath(path)
    if not under_root(norm_root, norm_path):
        fail("MANIFEST path is not a relative file: " + rel)
    return path


def cmd_uninstall(args):
    root = prefix_root(args)
    rels = read_manifest(root)
    if MANIFEST not in rels:
        rels = list(rels) + [MANIFEST]
    gone = 0
    dirs = set()
    norm_root = os.path.abspath(root)
    for rel in rels:
        path = installed_path(root, rel)
        if os.path.lexists(path) and os.path.isdir(path) and not os.path.islink(path):
            fail("MANIFEST path is a directory: " + rel)
        if os.path.lexists(path):
            os.remove(path)
            gone += 1
        d = os.path.dirname(os.path.abspath(path))
        while under_root(norm_root, d):
            dirs.add(d)
            parent = os.path.dirname(d)
            if parent == d:
                break
            d = parent
    # Also try the owned roots even if a listed file was already gone.
    dirs.add(os.path.join(norm_root, *DOC.split("/")))
    dirs.add(os.path.join(norm_root, "bin"))
    for d in sorted(dirs, key=len, reverse=True):
        try:
            os.rmdir(d)
        except OSError:
            pass
    print("removed " + str(gone) + " files from " + root)
    return 0


def main():
    ap = argparse.ArgumentParser(prog="package.py")
    sub = ap.add_subparsers(dest="cmd", required=True)
    b = sub.add_parser("build")
    b.add_argument("--version")
    b.add_argument("--out", default=os.path.join(ROOT, "dist"))
    b.add_argument("--binary", default=BIN)
    b.set_defaults(fn=cmd_build)
    v = sub.add_parser("verify")
    v.add_argument("archive")
    v.set_defaults(fn=cmd_verify)
    for name, fn in (("install", cmd_install), ("uninstall", cmd_uninstall)):
        s = sub.add_parser(name)
        s.add_argument("--prefix", required=True)
        s.add_argument("--destdir", default="")
        if name == "install":
            s.add_argument("--version")
            s.add_argument("--binary", default=BIN)
        s.set_defaults(fn=fn)
    args = ap.parse_args()
    return args.fn(args)


if __name__ == "__main__":
    sys.exit(main())
