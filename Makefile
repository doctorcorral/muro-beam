# Check the v1a book. Agda 2.7 and 2.8 both accept these flags.
# CI installs `agda` on PATH. A command-line AGDA= overrides this default.
AGDA  ?= agda
# Cap the Haskell RTS so a check stays inside a few gigabytes.
RTS   ?= +RTS -M3G -A64M -RTS
# --no-libraries: the vendored stdlib ships extra .agda-lib files.
AFLAGS := --no-libraries \
	-i agda \
	-i vendor/muro/agda \
	-i vendor/agda-stdlib/src \
	--warning=noUnsupportedIndexedMatch

# make install and make uninstall use PREFIX and DESTDIR as usual.
PREFIX ?= /usr/local
DESTDIR ?=

.PHONY: agda audit book book-show conformance images \
	malonzo-image muro-beam build runner emit-check \
	package install uninstall clean-package
agda:
	$(AGDA) $(RTS) $(AFLAGS) --safe agda/MuroBeam.agda

# MAlonzo event lists against the book printer. agda writes the Haskell
# and does not call GHC. scripts/conform.py compiles the driver with
# -O0 -j1 and diffs the two runs. --ghc-dont-call-ghc keeps the audit
# on --safe modules: the driver is scripts/, not an Agda main.
# Conform and the muro-beam CLI share MuroBeam.Show, so this
# comparison also pins the binary's event spelling and decimals.
conformance: book-show
	$(AGDA) $(RTS) $(AFLAGS) --safe --ghc --ghc-dont-call-ghc \
		--compile-dir=. \
		agda/MuroBeam/Conform.agda
	python3 scripts/conform.py

# The Muro book. smoke.muro imports the runtime book except the
# scheduler and the conformance printer. book/show.muro imports both.
# The archive is Hex muro 0.20.33. show.muro is book-show, so a printer
# typo fails that target and does not have to ride inside smoke.muro.
book:
	mix muro.check book/smoke.muro

book-show:
	mix muro.check book/show.muro

# Refuse holes, postulated code, and a module that is not --safe.
audit:
	python3 scripts/audit.py

# Parse, load, and run the checked-in images. agda writes the Haskell
# and does not call GHC. scripts/run_image.py compiles the pid-0 driver.
# scripts/build_runner.py writes MAlonzo/RunnerMain.hs and links
# muro-beam. That main reads the file, the fuel, and the optional
# --input bytes. load, the input parser, and drive stay in RunImage,
# which is --safe. The printed line is showDrove
# from MuroBeam.Show, the same printer make conformance checks.
malonzo-image:
	$(AGDA) $(RTS) $(AFLAGS) --safe --ghc --ghc-dont-call-ghc \
		--compile-dir=. \
		agda/MuroBeam/RunImage.agda

images: malonzo-image
	python3 scripts/run_image.py

# VERSION, if set, is what muro-beam --version prints. Otherwise
# build_runner.py takes git describe, the default make package uses.
muro-beam: malonzo-image
	python3 scripts/build_runner.py $(if $(VERSION),--version "$(VERSION)")

build: muro-beam

runner: muro-beam
	python3 scripts/test_runner.py

# Hex muro 0.22.13 emits suc and plus 2 3 into a private MIX_HOME.
# The book pin stays 0.20.33. vendor/muro stays v0.20.32.
emit-check: muro-beam
	python3 scripts/emit_check.py

# B5. dist/muro-beam-<version>-<os>-<arch>.tar.gz and its .sha256,
# from the binary make muro-beam links. VERSION overrides the
# git describe default. install and uninstall write the same tree
# under $(DESTDIR)$(PREFIX). package and install refuse a binary whose
# --version differs, and the muro-beam step relinks with VERSION.
# See docs/INSTALL.md.
package: muro-beam
	python3 scripts/package.py build $(if $(VERSION),--version "$(VERSION)")

install: muro-beam
	python3 scripts/package.py install --prefix "$(PREFIX)" \
		$(if $(DESTDIR),--destdir "$(DESTDIR)") \
		$(if $(VERSION),--version "$(VERSION)")

uninstall:
	python3 scripts/package.py uninstall --prefix "$(PREFIX)" \
		$(if $(DESTDIR),--destdir "$(DESTDIR)")

# Remove dist/, the output of make package. It does not remove
# MAlonzo/ or the muro-beam binary.
clean-package:
	rm -rf dist
