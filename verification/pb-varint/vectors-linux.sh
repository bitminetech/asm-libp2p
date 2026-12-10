#!/bin/sh
# Run direct vectors against the production core, with one test-only jump to
# its local entry. Run after platform/build-all.sh in the pinned build image.
set -eu
for isa in x86_64 arm64 riscv64; do
    case "$isa" in
        x86_64) target=x86_64-linux-gnu; flags='-march=x86-64'; jump='jmp libp2p_pb_varint'; qemu=qemu-x86_64 ;;
        arm64) target=aarch64-linux-gnu; flags='-march=armv8-a'; jump='b libp2p_pb_varint'; qemu=qemu-aarch64 ;;
        riscv64) target=riscv64-linux-gnu; flags='-march=rv64gc -mabi=lp64d'; jump='j libp2p_pb_varint'; qemu=qemu-riscv64 ;;
    esac
    out="build/linux-$isa"
    printf '.include "libp2p.s"\n.text\n.globl test_pb_varint\ntest_pb_varint:\n%s\n' "$jump" > "$out/pb-varint-test.s"
    # flags is a fixed list of compiler options from the case statement.
    # shellcheck disable=SC2086
    clang --target="$target" $flags -Iinclude -Ibuild/deps/asm-crypto/include -Ibuild/deps/asm-quic/include \
        -Iplatform/linux -I"asm/core/$isa" -c "$out/pb-varint-test.s" -o "$out/pb-varint-test.o"
    # shellcheck disable=SC2086
    clang --target="$target" $flags -std=c11 -O2 -Wall -Wextra -Werror -static -fuse-ld=lld \
        verification/pb-varint/vectors.c "$out/pb-varint-test.o" "$out/shell.o" \
        "$out"/crypto-*.o "$out/quic.o" -o "$out/pb-varint-test"
    "$qemu" "$out/pb-varint-test"
done
