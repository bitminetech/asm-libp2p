#!/bin/sh
# Run direct vectors against the production core, with one test-only jump to
# its local entry. Run after platform/build-all.sh in the pinned build image.
set -eu
vectors=${1:-tests/runner/pb-size.c}
for isa in x86_64 arm64 riscv64; do
    case "$isa" in
        x86_64) target=x86_64-linux-gnu; flags='-march=x86-64'; jump='jmp libp2p_pb_size'; qemu=qemu-x86_64; slots="32, 48" ;;
        arm64) target=aarch64-linux-gnu; flags='-march=armv8-a'; jump='b libp2p_pb_size'; qemu=qemu-aarch64; slots="96, 112" ;;
        riscv64) target=riscv64-linux-gnu; flags='-march=rv64gc -mabi=lp64d'; jump='j libp2p_pb_size'; qemu=qemu-riscv64; slots="112, 128" ;;
    esac
    out="build/linux-$isa"
    cat > "$out/pb-size-test.s" <<EOF
.include "libp2p.s"
.text
.globl test_pb_size
test_pb_size:
    $jump
FUNCTION test_pb_size_wrapped
    ENTER 32
    PB_SIZE_CALL $slots, 1
    LEAVE 32
END_FUNCTION test_pb_size_wrapped
EOF
    # flags is a fixed list of compiler options from the case statement.
    # shellcheck disable=SC2086
    clang --target="$target" $flags -Iinclude -Ibuild/deps/asm-crypto/include -Ibuild/deps/asm-quic/include \
        -Iplatform/linux -I"asm/core/$isa" -c "$out/pb-size-test.s" -o "$out/pb-size-test.o"
    # shellcheck disable=SC2086
    clang --target="$target" $flags -std=c11 -O2 -Wall -Wextra -Werror -static -fuse-ld=lld \
        "$vectors" "$out/pb-size-test.o" "$out/shell.o" \
        "$out"/crypto-*.o "$out/quic.o" -o "$out/pb-size-test"
    "$qemu" "$out/pb-size-test"
done
