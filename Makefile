.PHONY: doctor gen gen-check crosscheck audit check test build

EXAMPLE := examples/prim_fifo_sync/design.toml
RTLLINK := ./rtllink

doctor:
	$(RTLLINK) doctor $(EXAMPLE)

gen:
	$(RTLLINK) gen $(EXAMPLE)

gen-check:
	$(RTLLINK) gen $(EXAMPLE) --check

crosscheck:
	$(RTLLINK) crosscheck $(EXAMPLE)

audit:
	$(RTLLINK) audit $(EXAMPLE)

check:
	$(RTLLINK) check $(EXAMPLE)

test:
	PYTHONPATH=cli python3 -m unittest discover -s tests -v

build:
	lake build
