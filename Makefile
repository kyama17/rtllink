.PHONY: doctor gen gen-check crosscheck audit check check-m1 test build

M0 := examples/prim_fifo_sync/design.toml
ARB := examples/prim_arbiter_ppc/design.toml
ASYNC := examples/prim_fifo_async/design.toml
RTLLINK := ./rtllink

doctor:
	$(RTLLINK) doctor $(M0)

gen:
	$(RTLLINK) gen $(M0)

gen-check:
	$(RTLLINK) gen $(M0) --check

crosscheck:
	$(RTLLINK) crosscheck $(M0)

audit:
	$(RTLLINK) audit $(M0)

check:
	$(RTLLINK) check $(M0)

check-m1:
	$(RTLLINK) check $(M0)
	$(RTLLINK) check $(ARB)
	$(RTLLINK) check $(ASYNC)

test:
	PYTHONPATH=cli python3 -m unittest discover -s tests -v

build:
	lake build
