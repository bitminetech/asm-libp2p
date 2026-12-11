#!/bin/sh
set -eu
for isa in x86_64 arm64 riscv64; do
    case "$isa" in
      x86_64) target=x86_64-linux-gnu; march="-march=x86-64"; runner="" ;;
      arm64) target=aarch64-linux-gnu; march="-march=armv8-a"; runner=qemu-aarch64 ;;
      riscv64) target=riscv64-linux-gnu; march="-march=rv64gc -mabi=lp64d"; runner=qemu-riscv64 ;;
    esac
    out=build/linux-$isa
    printf '.include "libp2p.s"\n.globl libp2p_list_outbound\n' > "$out/list-outbound-test.s"
    clang --target="$target" $march -Iinclude -Ibuild/deps/asm-crypto/include \
      -Ibuild/deps/asm-quic/include -Iplatform/linux -I"asm/core/$isa" \
      -c "$out/list-outbound-test.s" -o "$out/list-outbound-test.o"
    clang --target="$target" $march -std=c11 -O2 -Wall -Wextra -Werror -static -fuse-ld=lld \
      verification/list-outbound/vectors.c "$out/list-outbound-test.o" "$out/shell.o" \
      "$out"/crypto-*.o "$out/quic.o" -o "$out/list-outbound-vectors"
    $runner "$out/list-outbound-vectors"
done
