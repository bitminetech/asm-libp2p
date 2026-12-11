#!/bin/sh
# Run connection handle packing vectors against the production core on each Linux ISA.
# Run after platform/build-all.sh in the pinned build image.
set -eu
vectors=${1:-tests/runner/conn-handle.c}
for isa in x86_64 arm64 riscv64; do
    case "$isa" in
        x86_64) target=x86_64-linux-gnu; flags='-march=x86-64'; jump='jmp libp2p_conn_handle'; qemu=qemu-x86_64 ;;
        arm64) target=aarch64-linux-gnu; flags='-march=armv8-a'; jump='b libp2p_conn_handle'; qemu=qemu-aarch64 ;;
        riscv64) target=riscv64-linux-gnu; flags='-march=rv64gc -mabi=lp64d'; jump='j libp2p_conn_handle'; qemu=qemu-riscv64 ;;
    esac
    out="build/linux-$isa"
    cat > "$out/conn-handle-test.s" <<EOF
.include "libp2p.s"
.text
.globl test_conn_handle
test_conn_handle:
    $jump
EOF
    # flags is a fixed list of compiler options from the case statement.
    # shellcheck disable=SC2086
    clang --target="$target" $flags -Iinclude -Ibuild/deps/asm-crypto/include -Ibuild/deps/asm-quic/include \
        -Iplatform/linux -I"asm/core/$isa" -c "$out/conn-handle-test.s" -o "$out/conn-handle-test.o"
    # shellcheck disable=SC2086
    clang --target="$target" $flags -std=c11 -O2 -Wall -Wextra -Werror -static -fuse-ld=lld \
        "$vectors" "$out/conn-handle-test.o" "$out/shell.o" \
        "$out"/crypto-*.o "$out/quic.o" -o "$out/conn-handle-test"
    "$qemu" "$out/conn-handle-test"
done
