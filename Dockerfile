# Issue #75: one image containing yosys-slang + Lean 4 + rtllink.
# Build from the repository root:  docker build -t rtllink:dev .
# The pinned OSS CAD Suite build below ships yosys with the slang plugin.
FROM ubuntu:24.04

ARG DEBIAN_FRONTEND=noninteractive
ARG OSS_CAD_SUITE_TAG=2025-01-20
ARG OSS_CAD_SUITE_DATE=20250120
ARG LEAN_TOOLCHAIN=leanprover/lean4:v4.36.0

RUN apt-get update && apt-get install -y --no-install-recommends \
        ca-certificates curl git build-essential python3 python3-pip \
        python3-venv xz-utils libffi-dev \
    && rm -rf /var/lib/apt/lists/*

# Yosys + yosys-slang (slang.so) + optional Icarus/Verilator.
RUN curl -fsSL \
        "https://github.com/YosysHQ/oss-cad-suite-build/releases/download/${OSS_CAD_SUITE_TAG}/oss-cad-suite-linux-x64-${OSS_CAD_SUITE_DATE}.tgz" \
        | tar -xz -C /opt

# Lean: elan reads the repository's lean-toolchain pin; install the same
# version explicitly so the image is useful before the workspace is mounted.
RUN curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf \
        | sh -s -- -y --default-toolchain "${LEAN_TOOLCHAIN}"

ENV PATH="/opt/oss-cad-suite/bin:/root/.elan/bin:${PATH}"
ENV YOSYS_SLANG_PLUGIN="/opt/oss-cad-suite/share/yosys/plugins/slang.so"
ENV RTLLINK_HOME="/opt/rtllink"

COPY . /opt/rtllink
WORKDIR /opt/rtllink

# mathlib + the rtllink Lean library, then the editable Python launcher.
RUN lake update \
    && lake exe cache get \
    && lake build \
    && python3 -m venv /opt/rtllink/.venv \
    && /opt/rtllink/.venv/bin/pip install --no-cache-dir -e /opt/rtllink

ENV PATH="/opt/rtllink/.venv/bin:${PATH}"

# A devcontainer bind-mounts the checkout here; `postCreateCommand` prepares
# its own .lake cache.  Running the image directly uses /opt/rtllink.
WORKDIR /workspaces/rtllink
CMD ["/bin/bash"]
