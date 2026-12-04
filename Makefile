# Build / install the port as a Lambdapi package (the opam entry point).
# Day-to-day development uses ./check.py (cold build + gates); this Makefile
# is what `opam install` runs: `make` compiles every module to .lpo, and
# `make install` copies lambdapi.pkg + *.lp + *.lpo under <lib_root>/ZF.
MAKEFLAGS += -r -k -j$(shell nproc 2>/dev/null || sysctl -n hw.ncpu 2>/dev/null || echo 1)

LPO_MK := lpo.mk

LP  := $(wildcard *.lp)
LPO := $(LP:%.lp=%.lpo)

.PHONY: default
default: $(LPO)

LP_OPTIONS = -c -v 0

%.lpo: %.lp
	@echo lambdapi check $< ...
	@lambdapi check $(LP_OPTIONS) $<

include $(LPO_MK)

$(LPO_MK): lambdapi.pkg $(LP)
	@echo create/update $@ ...
	@lambdapi depend $(LP) > $@

.PHONY: clean
clean:
	-rm -f $(LPO) $(LPO_MK)

.PHONY: install
install: lambdapi.pkg $(LP) $(LPO)
	@echo lambdapi install ...
	@lambdapi install

.PHONY: uninstall
uninstall: lambdapi.pkg
	@echo lambdapi uninstall ...
	@lambdapi uninstall
