# Install

`muro-beam` is one binary. Agda writes it as Haskell (MAlonzo) from the `--safe` modules, and `scripts/build_runner.py` links it with GHC. This page covers three ways to get it: from an archive, from source, and into a prefix with `make install`. No archive is published yet. `make package` builds one for the machine it runs on.

## From an archive

An archive is `muro-beam-<version>-<os>-<arch>.tar.gz`, for example `muro-beam-0.1.0-linux-x86_64.tar.gz`. A `.sha256` file sits beside it.

```sh
# Linux
sha256sum -c muro-beam-0.1.0-linux-x86_64.tar.gz.sha256
# macOS
shasum -a 256 -c muro-beam-0.1.0-darwin-aarch64.tar.gz.sha256

tar -xzf muro-beam-0.1.0-linux-x86_64.tar.gz
cd muro-beam-0.1.0-linux-x86_64
./bin/muro-beam share/doc/muro-beam/examples/images/plus.mbi
```

The last line prints `stuck 0` and keeps `v5`. Pure images stop `stuck` with the nat they kept. `./bin/muro-beam --version` prints `muro-beam 0.1.0`, the same version as the archive name and `BUILD-INFO`. `--help` lists the flags and the exit codes. The exit codes are in the [README](../README.md#run).

The top directory is a prefix tree. Copy it into a prefix to install it:

```sh
cp -R . ~/.local        # or /usr/local, with sudo
```

```
bin/muro-beam
share/doc/muro-beam/README.md
share/doc/muro-beam/LICENSE
share/doc/muro-beam/BUILD-INFO
share/doc/muro-beam/MANIFEST
share/doc/muro-beam/docs/{INSTALL,DESIGN,IMAGE,RUNTIME-BOOK}.md
share/doc/muro-beam/examples/images/*
```

`BUILD-INFO` records the version, the commit, and the platform. `MANIFEST` lists every regular file in that tree, one relative path per line, sorted. The links in the README that point at the source tree (`book/`, `agda/`) are the repository's, not the archive's.

The binary is linked dynamically by GHC against the system C library and GMP. An archive runs on the operating system and architecture in its name, on a C library at least as new as the one it was built with. On Linux, `ldd bin/muro-beam` lists what it needs; on macOS, `otool -L bin/muro-beam`. The archive does not need Agda, GHC, or Python at run time.

## From source

You need:

| Tool | Version |
| --- | --- |
| Agda | 2.8.0 (`make agda` also checks on 2.7.0.1) |
| GHC | 9.8.4 |
| Agda standard library | v2.3, in `vendor/agda-stdlib` |
| muro grade lattice | the `vendor/muro` submodule, `v0.20.32` |
| Python | 3, for `scripts/` |
| make | any |

The Agda step is capped at 3 GB of heap (`RTS` in the Makefile). The link step uses `-O0 -j1`.

```sh
git clone --recurse-submodules https://github.com/doctorcorral/muro-beam.git
cd muro-beam
git clone --depth 1 --branch v2.3 https://github.com/agda/agda-stdlib.git vendor/agda-stdlib
make muro-beam
./muro-beam examples/images/plus.mbi
```

`make muro-beam` is also `make build`. It checks `MuroBeam.RunImage` with `--safe`, writes the Haskell, and links `./muro-beam`. The first run is a cold compile of the whole model and takes a while. Later runs reuse `MAlonzo/`.

## Build an archive

```sh
make package
```

That writes `dist/muro-beam-<version>-<os>-<arch>.tar.gz` and its `.sha256`. The version is `git describe --tags --always --dirty` without a leading `v`. `make package VERSION=0.1.0` sets it.

The binary carries its version too. `scripts/build_runner.py` fixes the line `muro-beam --version` prints when it links, from the same default or from `VERSION`, so `make muro-beam VERSION=0.1.0` links a binary that prints `muro-beam 0.1.0`. `make package` and `make install` pass `VERSION` to that link step, and `scripts/package.py` runs the binary's `--version` and refuses a binary that reports another version than the one it would write into `BUILD-INFO` and the archive name. A binary linked before a commit or an edit reports the old `git describe`; `make muro-beam` relinks it. Without git and without `VERSION` the binary reports `unknown`, and `make package` asks for a version. The platform is the host's `uname`, with `arm64` spelled `aarch64`. `make clean-package` removes `dist/`. It does not remove `MAlonzo/` or the `muro-beam` binary.

The archive is reproducible for one binary and one commit. Members are sorted and owned by root, with modes `0755` and `0644`. Every member has one time, `SOURCE_DATE_EPOCH` or else the commit time. The gzip header carries no time. The binary itself is whatever GHC linked on that machine, so two machines can write two different archives for one commit.

Check an archive before you hand it on:

```sh
python3 scripts/package.py verify dist/muro-beam-0.1.0-linux-x86_64.tar.gz
```

That compares the checksum, refuses a member that is not a regular file or a directory or that leaves the top directory, checks that `bin/muro-beam`, `BUILD-INFO`, and `MANIFEST` are regular files, and checks that `MANIFEST` lists every regular file and that `bin/muro-beam` is an executable.

## Install into a prefix

```sh
make install PREFIX=$HOME/.local
make uninstall PREFIX=$HOME/.local
```

`PREFIX` defaults to `/usr/local`. `DESTDIR` stages the tree for a package manager: `make install PREFIX=/usr DESTDIR=/tmp/stage` writes `/tmp/stage/usr/bin/muro-beam`. `install` writes the same files an archive holds, including `share/doc/muro-beam/MANIFEST`. `uninstall` reads that `MANIFEST`, removes the listed files and the manifest itself, and prunes empty directories under `share/doc/muro-beam` and an empty `bin`. It touches nothing else. If `MANIFEST` is missing, `uninstall` refuses and deletes nothing: it does not guess from the current source tree.

## Test

`make runner` builds the binary, runs the image tests, and then `scripts/test_package.py`. That test builds an archive twice and compares the bytes, runs `verify` on it and on a changed copy, a missing checksum, a non-hex checksum, a directory stand-in for `bin/muro-beam` and for `BUILD-INFO`, and a symlink member, extracts it and runs the shipped example images, installs into a temporary `DESTDIR` and compares that tree with the archive, uninstalls (including after the source images change, and with a space in `PREFIX` via `make`), refuses a missing `MANIFEST`, checks that a leading `v` is stripped from the default version, checks that the extracted and installed binaries print the version in `BUILD-INFO`, and checks the other refusals (a bad version, a relative prefix, a missing binary, a script in place of the binary, a binary that reports another version for `build` and for `install`, and an executable that is not `muro-beam`). `scripts/test_runner.py` checks `--version` and `-V` (exit 0, one line, nothing on stderr) and that `--help` lists `--version`.

## Not covered

- CI builds on Ubuntu 24.04 only. An archive for another system is a local build that nothing here has tested.
- Archives are not signed. The checksum guards against a bad download, not against a bad source.
- No workflow publishes an archive, and nothing here tags a version.
