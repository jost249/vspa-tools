# SPDX-License-Identifier: Apache-2.0
#   make check       without any NXP tool: whether translation and run work on this machine (bench/own.py). A minute or two
#   make example     from a text to a run with the tools of this repository only; `lake build` first
PYTHON ?= python3

check:
	@$(PYTHON) -I bench/own.py || { [ $$? = 77 ] && echo "nothing was tested here"; }

example:
	mkdir -p build
	../.lake/build/bin/vspa-as -o build/sum.o example/sum.sx
	$(PYTHON) -I ../scripts/vspa_link.py -o build/sum.elf build/sum.o
	$(PYTHON) -I example/sum.py build/sum.elf

.PHONY: check example
