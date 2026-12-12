#!/usr/bin/env python3
"""Generate the three hermetic Yosys-JSON images used by the issue #102 dogfood.

These are hand-written, deterministic netlists in the Yosys ``write_json``
schema.  They exist so the full CLI pipeline can run in an environment without
Yosys/yosys-slang: ``tests/test_issue102.py`` puts a yosys test double on PATH
that copies one of these images to the ``write_json`` target.  The images carry
a fixed SHA-256 pin and are **fixtures, not Yosys output**; docs/plans documents
how to re-pin them with a real toolchain.

Regenerate (only when deliberately changing a fixture):

    python3 tests/fixtures/dogfood/gen_netlists.py

Run with:  python3 tests/fixtures/dogfood/gen_netlists.py --check
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
W32 = 32


def b32(value: int) -> str:
    return format(value & ((1 << W32) - 1), f"0{W32}b")


def binary(value: int, width: int) -> str:
    return format(value & ((1 << width) - 1), f"0{width}b")


def cell(ctype: str, params: dict, conns: dict, src: str,
         port_directions: dict | None = None) -> dict:
    if port_directions is None:
        port_directions = {port: ("output" if port in ("Y", "Q") else "input")
                           for port in conns}
    return {
        "hide_name": 1,
        "type": ctype,
        "parameters": params,
        "attributes": {"src": src},
        "port_directions": port_directions,
        "connections": conns,
    }


def binary_params(**kw: int) -> dict:
    return {key: b32(value) for key, value in kw.items()}


def dff(q: list[int], d: list[int], src: str, *, reset_value: int = 0) -> dict:
    width = len(q)
    return cell(
        "$adff",
        {**binary_params(ARST_POLARITY=0, CLK_POLARITY=1, WIDTH=width),
         "ARST_VALUE": binary(reset_value, width)},
        {"ARST": [3], "CLK": [2], "D": list(d), "Q": list(q)},
        src,
    )


def eq(a: list, b: list, y: list[int], src: str) -> dict:
    return cell("$eq", binary_params(A_SIGNED=0, A_WIDTH=len(a),
                                     B_SIGNED=0, B_WIDTH=len(b), Y_WIDTH=1),
                {"A": list(a), "B": list(b), "Y": list(y)}, src)


def and2(a: list, b: list, y: list[int], src: str) -> dict:
    return cell("$and", binary_params(A_SIGNED=0, A_WIDTH=len(a),
                                      B_SIGNED=0, B_WIDTH=len(b), Y_WIDTH=1),
                {"A": list(a), "B": list(b), "Y": list(y)}, src)


def mux(a: list[int], b: list[int], s: list[int], y: list[int], src: str) -> dict:
    return cell("$mux", binary_params(WIDTH=len(y)),
                {"A": list(a), "B": list(b), "S": list(s), "Y": list(y)}, src)


def add2(a: list[int], b: list, y: list[int], src: str) -> dict:
    return cell("$add", binary_params(A_SIGNED=0, A_WIDTH=len(a),
                                      B_SIGNED=0, B_WIDTH=len(b), Y_WIDTH=len(y)),
                {"A": list(a), "B": list(b), "Y": list(y)}, src)


def ports(*, blackbox: bool = False) -> dict:
    table = {
        "clk_i": {"direction": "input", "bits": [2]},
        "rst_ni": {"direction": "input", "bits": [3]},
        "req_i": {"direction": "input", "bits": [4]},
        "sel_i": {"direction": "input", "bits": [5]},
        "req_chk_i": {"direction": "input", "bits": [6]},
        "data_i": {"direction": "input", "bits": [7, 8, 9, 10]},
        "data_o": {"direction": "output", "bits": [60, 61, 62, 63]},
        "ready_o": {"direction": "output", "bits": [70]},
        "state_o": {"direction": "output", "bits": [71, 72]},
    }
    if blackbox:
        table["sram_rdata_o"] = {"direction": "output", "bits": [50, 51, 52, 53]}
    return table


def netnames() -> dict:
    return {
        "state": {"hide_name": 0, "bits": [71, 72], "attributes": {"src": "fsm"}},
        "data_q": {"hide_name": 0, "bits": [60, 61, 62, 63],
                   "attributes": {"src": "datapath"}},
        "next_state": {"hide_name": 1, "bits": [30, 31], "attributes": {}},
        "data_d": {"hide_name": 1, "bits": [40, 41, 42, 43], "attributes": {}},
        "at_phase": {"hide_name": 1, "bits": [20], "attributes": {}},
        "write_en": {"hide_name": 1, "bits": [22], "attributes": {}},
    }


def module(name: str, cells: dict, *, blackbox: bool = False) -> dict:
    return {
        "attributes": {"src": f"tests/fixtures/dogfood/{name}/rtl/{name}.sv:1.1-1.1",
                       "top": b32(1), "hdlname": name},
        "parameter_default_values": {},
        "ports": ports(blackbox=blackbox),
        "cells": cells,
        "netnames": netnames(),
    }


def axi_lite_slave() -> dict:
    """AXI-Lite slave style FSM + 4-bit register map (multi-cycle)."""
    cells = {
        "$eq$phase": eq([71, 72], [b32(1)[0], "0"], [20],
                        "axi_lite_slave.sv:12.10-12.28"),
        "$and$req_phase": and2([4], [20], [21],
                               "axi_lite_slave.sv:13.10-13.30"),
        "$and$write_en": and2([21], [5], [22],
                              "axi_lite_slave.sv:14.10-14.32"),
        "$add$fsm": add2([71, 72], [4, "0"], [30, 31],
                         "axi_lite_slave.sv:17.20-17.38"),
        "$mux$reg_write": mux([60, 61, 62, 63], [7, 8, 9, 10], [22],
                              [40, 41, 42, 43], "axi_lite_slave.sv:19.18-19.34"),
        "$procdff$state": dff([71, 72], [30, 31],
                              "axi_lite_slave.sv:22.5-27.8"),
        "$procdff$reg": dff([60, 61, 62, 63], [40, 41, 42, 43],
                            "axi_lite_slave.sv:29.5-34.8"),
        "$and$ready": and2([4], [20], [70], "axi_lite_slave.sv:36.14-36.33"),
    }
    return {"creator": "rtllink issue #102 hermetic dogfood fixture (not Yosys output)",
            "modules": {"axi_lite_slave": module("axi_lite_slave", cells)}}


def spi_ctrl() -> dict:
    """SPI controller: shift register + byte-load FSM (multi-cycle)."""
    cells = {
        "$shl$shift": cell(
            "$shl",
            binary_params(A_SIGNED=0, A_WIDTH=4, B_SIGNED=0, B_WIDTH=2, Y_WIDTH=4),
            {"A": [60, 61, 62, 63], "B": [4, "0"], "Y": [30, 31, 32, 33]},
            "spi_ctrl.sv:12.18-12.36"),
        "$eq$phase": eq([71, 72], [b32(1)[0], "0"], [20],
                        "spi_ctrl.sv:13.10-13.28"),
        "$and$load_en": and2([20], [5], [22], "spi_ctrl.sv:14.10-14.30"),
        "$mux$load": mux([30, 31, 32, 33], [7, 8, 9, 10], [22],
                         [40, 41, 42, 43], "spi_ctrl.sv:16.18-16.34"),
        "$add$fsm": add2([71, 72], [4, "0"], [34, 35],
                         "spi_ctrl.sv:18.20-18.38"),
        "$procdff$state": dff([71, 72], [34, 35], "spi_ctrl.sv:21.5-26.8"),
        "$procdff$shift": dff([60, 61, 62, 63], [40, 41, 42, 43],
                              "spi_ctrl.sv:28.5-33.8"),
        "$and$ready": and2([4], [20], [70], "spi_ctrl.sv:35.14-35.33"),
    }
    return {"creator": "rtllink issue #102 hermetic dogfood fixture (not Yosys output)",
            "modules": {"spi_ctrl": module("spi_ctrl", cells)}}


def sram_memctrl() -> dict:
    """Memory controller with a declared blackbox SRAM (abstract output)."""
    cells = {
        "$eq$phase": eq([71, 72], ["0", b32(2)[1]], [20],
                        "sram_memctrl.sv:12.10-12.28"),
        "$and$read_en": and2([20], [4], [21],
                             "sram_memctrl.sv:13.10-13.30"),
        "$and$latch_en": and2([21], [5], [22],
                              "sram_memctrl.sv:14.10-14.32"),
        "$mux$read_latch": mux([60, 61, 62, 63], [50, 51, 52, 53], [22],
                               [40, 41, 42, 43], "sram_memctrl.sv:16.18-16.36"),
        "$add$fsm": add2([71, 72], [4, "0"], [30, 31],
                         "sram_memctrl.sv:18.20-18.38"),
        "$procdff$state": dff([71, 72], [30, 31],
                              "sram_memctrl.sv:21.5-26.8"),
        "$procdff$data": dff([60, 61, 62, 63], [40, 41, 42, 43],
                             "sram_memctrl.sv:28.5-33.8"),
        "$and$ready": and2([4], [20], [70], "sram_memctrl.sv:35.14-35.33"),
        "u_sram": {
            "hide_name": 0,
            "type": "sram_1rw",
            "parameters": {"WIDTH": "4", "DEPTH": "16", "INIT": "0x0"},
            "attributes": {"src": "sram_memctrl.sv:38.3-40.40"},
            "port_directions": {"A": "input", "Y": "output"},
            "connections": {"A": [7, 8, 9, 10], "Y": [50, 51, 52, 53]},
        },
    }
    return {"creator": "rtllink issue #102 hermetic dogfood fixture (not Yosys output)",
            "modules": {"sram_memctrl": module("sram_memctrl", cells, blackbox=True)}}


PROJECTS = {
    "axi_lite_slave": axi_lite_slave,
    "spi_ctrl": spi_ctrl,
    "sram_memctrl": sram_memctrl,
}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="verify the checked-in JSON is byte-identical")
    args = parser.parse_args()
    bad = []
    for name, build in PROJECTS.items():
        path = HERE / name / "netlist.json"
        text = json.dumps(build(), indent=2, sort_keys=True,
                          ensure_ascii=False) + "\n"
        if args.check:
            if not path.is_file() or path.read_text(encoding="utf-8") != text:
                bad.append(name)
            print(f"{name}: sha256={hashlib.sha256(text.encode()).hexdigest()}")
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
            print(f"wrote {path.relative_to(HERE.parent.parent.parent)} "
                  f"sha256={hashlib.sha256(text.encode()).hexdigest()}")
    return 1 if bad else 0


if __name__ == "__main__":
    raise SystemExit(main())
