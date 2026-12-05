// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// SilicaMine build shim, NOT an upstream file.
//
// This is a minimal replacement for
//   hw/ip/prim/rtl/prim_util_pkg.sv
// at OpenTitan commit d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e.
//
// Why: Yosys 0.71+164 refuses the upstream `return` statement in a function
// (`prim_util_pkg.sv:...: syntax error, unexpected '?'`).  The FIFO closure
// only uses `vbits`, so the rest of the package is not needed.  The body below
// is the upstream non-XCELIUM branch of `vbits`, rewritten in assignment form:
//
//   return (value == 1) ? 1 : $clog2(value);
//
// For the claimed instance `Depth = 2` the calls are `vbits(2)` and `vbits(3)`,
// i.e. 1 and 2.  The stub is part of the trusted base, not upstream.
package prim_util_pkg;
  function automatic integer vbits(input integer value);
    vbits = (value == 1) ? 1 : $clog2(value);
  endfunction
endpackage
