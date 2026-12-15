#!/bin/sh
# Compile an offline test entry for the local production leaf, or link its
# already-compiled Mach-O object using the native macOS toolchain.
set -eu
os=$1
isa=$2
out=$3
vectors=$4
case "$os:$isa" in
    linux:x86_64) target=x86_64-linux-gnu; flags='-march=x86-64'; jump=jmp ;;
    linux:arm64) target=aarch64-linux-gnu; flags='-march=armv8-a'; jump=b ;;
    linux:riscv64) target=riscv64-linux-gnu; flags='-march=rv64gc -mabi=lp64d'; jump=j ;;
    windows:x86_64) target=x86_64-w64-windows-gnu; mingw=x86_64-w64-mingw32; flags='-march=x86-64'; jump=jmp ;;
    windows:arm64) target=aarch64-w64-windows-gnu; mingw=aarch64-w64-mingw32; flags='-march=armv8-a'; jump=b ;;
    macos:x86_64) target=x86_64-apple-macos11; flags=''; jump=jmp ;;
    macos:arm64) target=arm64-apple-macos11; flags=''; jump=b ;;
    *) exit 2 ;;
esac

if [ "${5:-}" != link ]; then
    cat > "$out/seen-args-test.s" <<ASM
.include "libp2p.s"
.text
FUNCTION test_libp2p_seen_args
    UNWIND_END_PROLOGUE
    $jump libp2p_seen_args
END_FUNCTION test_libp2p_seen_args
ASM
    case "$isa" in
        arm64) cat >> "$out/seen-args-test.s" <<'ASM'
FUNCTION test_seen_find
    ENTER   96
    mov     x27, x0
    mov     x0, x1
    mov     x1, x2
    FIND_CACHE 96, libp2p_seen_args, libp2p_seen_find
    LEAVE   96
END_FUNCTION test_seen_find
FUNCTION test_seen_drop_tail
    ENTER   0
    mov     x27, x0
    bl      libp2p_seen_drop_tail
    LEAVE   0
END_FUNCTION test_seen_drop_tail
ASM
        ;;
        x86_64) cat >> "$out/seen-args-test.s" <<'ASM'
FUNCTION test_seen_find
    ENTER   96
    mov     %rdi, %r15
    mov     %rsi, %rdi
    mov     %rdx, %rsi
    FIND_CACHE 32, libp2p_seen_args, libp2p_seen_find
    LEAVE   96
END_FUNCTION test_seen_find
FUNCTION test_seen_drop_tail
    ENTER   0
    mov     %rdi, %r15
    call    libp2p_seen_drop_tail
    LEAVE   0
END_FUNCTION test_seen_drop_tail
ASM
        ;;
        riscv64) cat >> "$out/seen-args-test.s" <<'ASM'
FUNCTION test_seen_find
    ENTER   96
    mv      s9, a0
    mv      a0, a1
    mv      a1, a2
    FIND_CACHE 112, libp2p_seen_args, libp2p_seen_find
    LEAVE   96
END_FUNCTION test_seen_find
FUNCTION test_seen_drop_tail
    ENTER   0
    mv      s9, a0
    call    libp2p_seen_drop_tail
    LEAVE   0
END_FUNCTION test_seen_drop_tail
ASM
        ;;
    esac
    # shellcheck disable=SC2086
    clang --target="$target" $flags -Iinclude -Ibuild/deps/asm-crypto/include \
        -Ibuild/deps/asm-quic/include -I"platform/$os" -I"asm/core/$isa" \
        -c "$out/seen-args-test.s" -o "$out/seen-args-test.o"
fi

case "$os:${5:-}" in
    linux:)
        # shellcheck disable=SC2086
        clang --target="$target" $flags -std=c11 -O2 -Wall -Wextra -Werror -static -fuse-ld=lld \
            "$vectors" "$out/seen-args-test.o" "$out"/crypto-*.o "$out/quic.o" -o "$out/seen-args-test"
        ;;
    windows:)
        # shellcheck disable=SC2086
        "/opt/llvm-mingw/bin/$mingw-clang" $flags -std=c11 -O2 -Wall -Wextra -Werror -static \
            "$vectors" "$out/seen-args-test.o" "$out"/crypto-*.o "$out/quic.o" -o "$out/seen-args-test.exe"
        ;;
    macos:) ;;
    macos:link)
        clang -arch "$isa" -mmacosx-version-min=11.0 -std=c11 -O2 -Wall -Wextra -Werror \
            "$vectors" "$out/seen-args-test.o" "$out"/crypto-*.o "$out/quic.o" -o "$out/seen-args-test"
        ;;
    *) exit 2 ;;
esac
