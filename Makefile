.PHONY: doctor gen gen-check crosscheck audit check check-m1 check-all xcheck test build

WIDE := examples/prim_arbiter_wide/design.toml

M0 := examples/prim_fifo_sync/design.toml
ARB := examples/prim_arbiter_ppc/design.toml
ASYNC := examples/prim_fifo_async/design.toml
XCHECK := examples/skid_buffer_x/design.toml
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

check-all: check-m1
	$(RTLLINK) check $(XCHECK)
	$(RTLLINK) check $(WIDE)

xcheck:
	$(RTLLINK) xcheck $(XCHECK)

test:
	PYTHONPATH=cli python3 -m unittest discover -s tests -v

build:
	lake build
