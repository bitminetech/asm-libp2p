#!/bin/sh
# Run IDONTWANT ring vectors against the production core on each Linux ISA.
# Run after platform/build-all.sh in the pinned build image.
set -eu
vectors=${1:-tests/runner/dw-ring.c}
for isa in x86_64 arm64 riscv64; do
    case "$isa" in
        x86_64) target=x86_64-linux-gnu; flags='-march=x86-64'; jump='jmp libp2p_dw_ring'; qemu=qemu-x86_64 ;;
        arm64) target=aarch64-linux-gnu; flags='-march=armv8-a'; jump='b libp2p_dw_ring'; qemu=qemu-aarch64 ;;
        riscv64) target=riscv64-linux-gnu; flags='-march=rv64gc -mabi=lp64d'; jump='j libp2p_dw_ring'; qemu=qemu-riscv64 ;;
    esac
    out="build/linux-$isa"
    cat > "$out/dw-ring-test.s" <<EOF
.include "libp2p.s"
.text
.globl test_dw_ring
test_dw_ring:
    $jump
EOF
    # flags is a fixed list of compiler options from the case statement.
    # shellcheck disable=SC2086
    clang --target="$target" $flags -Iinclude -Ibuild/deps/asm-crypto/include -Ibuild/deps/asm-quic/include \
        -Iplatform/linux -I"asm/core/$isa" -c "$out/dw-ring-test.s" -o "$out/dw-ring-test.o"
    # shellcheck disable=SC2086
    clang --target="$target" $flags -std=c11 -O2 -Wall -Wextra -Werror -static -fuse-ld=lld \
        "$vectors" "$out/dw-ring-test.o" "$out/shell.o" \
        "$out"/crypto-*.o "$out/quic.o" -o "$out/dw-ring-test"
    "$qemu" "$out/dw-ring-test"
done
