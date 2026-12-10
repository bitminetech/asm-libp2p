#!/bin/sh
# Run direct vectors against the production core, with one test-only jump to
# its local entry. Run after platform/build-all.sh in the pinned build image.
set -eu
for isa in x86_64 arm64 riscv64; do
    case "$isa" in
        x86_64) target=x86_64-linux-gnu; flags='-march=x86-64'; jump='jmp libp2p_varint_put'; qemu=qemu-x86_64 ;;
        arm64) target=aarch64-linux-gnu; flags='-march=armv8-a'; jump='b libp2p_varint_put'; qemu=qemu-aarch64 ;;
        riscv64) target=riscv64-linux-gnu; flags='-march=rv64gc -mabi=lp64d'; jump='j libp2p_varint_put'; qemu=qemu-riscv64 ;;
    esac
    out="build/linux-$isa"
    printf '.include "libp2p.s"\n.text\n.globl test_varint_put\ntest_varint_put:\n%s\n' "$jump" > "$out/varint-put-test.s"
    # flags is a fixed list of compiler options from the case statement.
    # shellcheck disable=SC2086
    clang --target="$target" $flags -Iinclude -Ibuild/deps/asm-crypto/include -Ibuild/deps/asm-quic/include \
        -Iplatform/linux -I"asm/core/$isa" -c "$out/varint-put-test.s" -o "$out/varint-put-test.o"
    # shellcheck disable=SC2086
    clang --target="$target" $flags -std=c11 -O2 -Wall -Wextra -Werror -static -fuse-ld=lld \
        tests/runner/varint_put.c "$out/varint-put-test.o" "$out/shell.o" \
        "$out"/crypto-*.o "$out/quic.o" -o "$out/varint-put-test"
    "$qemu" "$out/varint-put-test"
done
