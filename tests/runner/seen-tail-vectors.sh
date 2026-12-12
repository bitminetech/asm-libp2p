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
    cat > "$out/seen-tail-test.s" <<ASM
.include "libp2p.s"
.text
FUNCTION test_libp2p_seen_tail
    UNWIND_END_PROLOGUE
    $jump libp2p_seen_tail
END_FUNCTION test_libp2p_seen_tail
ASM
    case "$isa" in
        arm64) cat >> "$out/seen-tail-test.s" <<'ASM'
FUNCTION test_seen_expire
    ENTER   0
    mov     x27, x0
    mov     x28, x1
    bl      libp2p_seen_expire
    LEAVE   0
END_FUNCTION test_seen_expire
FUNCTION test_seen_add
    ENTER   0
    mov     x27, x0
    mov     x28, x1
    mov     x0, x2
    mov     x1, x3
    mov     x2, x4
    mov     x3, x5
    bl      libp2p_seen_add
    LEAVE   0
END_FUNCTION test_seen_add
ASM
        ;;
        x86_64) cat >> "$out/seen-tail-test.s" <<'ASM'
FUNCTION test_seen_expire
    ENTER   0
    mov     %rdi, %r15
    mov     %rsi, %r14
    call    libp2p_seen_expire
    LEAVE   0
END_FUNCTION test_seen_expire
FUNCTION test_seen_add
    ENTER   0
    mov     %rdi, %r15
    mov     %rsi, %r14
    mov     %rdx, %rdi
    mov     %rcx, %rsi
    mov     %r8, %rdx
    mov     %r9, %rcx
    call    libp2p_seen_add
    LEAVE   0
END_FUNCTION test_seen_add
ASM
        ;;
        riscv64) cat >> "$out/seen-tail-test.s" <<'ASM'
FUNCTION test_seen_expire
    ENTER   0
    mv      s9, a0
    mv      s10, a1
    call    libp2p_seen_expire
    LEAVE   0
END_FUNCTION test_seen_expire
FUNCTION test_seen_add
    ENTER   0
    mv      s9, a0
    mv      s10, a1
    mv      a0, a2
    mv      a1, a3
    mv      a2, a4
    mv      a3, a5
    call    libp2p_seen_add
    LEAVE   0
END_FUNCTION test_seen_add
ASM
        ;;
    esac
    # shellcheck disable=SC2086
    clang --target="$target" $flags -Iinclude -Ibuild/deps/asm-crypto/include \
        -Ibuild/deps/asm-quic/include -I"platform/$os" -I"asm/core/$isa" \
        -c "$out/seen-tail-test.s" -o "$out/seen-tail-test.o"
fi

case "$os:${5:-}" in
    linux:)
        # shellcheck disable=SC2086
        clang --target="$target" $flags -std=c11 -O2 -Wall -Wextra -Werror -static -fuse-ld=lld \
            "$vectors" "$out/seen-tail-test.o" "$out"/crypto-*.o "$out/quic.o" -o "$out/seen-tail-test"
        ;;
    windows:)
        # shellcheck disable=SC2086
        "/opt/llvm-mingw/bin/$mingw-clang" $flags -std=c11 -O2 -Wall -Wextra -Werror -static \
            "$vectors" "$out/seen-tail-test.o" "$out"/crypto-*.o "$out/quic.o" -o "$out/seen-tail-test.exe"
        ;;
    macos:) ;;
    macos:link)
        clang -arch "$isa" -mmacosx-version-min=11.0 -std=c11 -O2 -Wall -Wextra -Werror \
            -Wl,-map,"$out/seen-tail-test.map" \
            "$vectors" "$out/seen-tail-test.o" "$out"/crypto-*.o "$out/quic.o" -o "$out/seen-tail-test"
        ;;
    *) exit 2 ;;
esac
