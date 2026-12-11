#!/bin/sh
set -eu
for isa in x86_64 arm64 riscv64; do
    out="build/linux-$isa"
    tests/runner/list-outbound-vectors.sh linux "$isa" "$out" verification/list-outbound/vectors.c
    case "$isa" in
      x86_64) "$out/list-outbound-test" ;;
      arm64) qemu-aarch64 "$out/list-outbound-test" ;;
      riscv64) qemu-riscv64 "$out/list-outbound-test" ;;
    esac
done
