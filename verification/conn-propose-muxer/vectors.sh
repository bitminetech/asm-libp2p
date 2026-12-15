#!/bin/sh
# Compile an offline test entry for the local production function, or link its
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
    cat > "$out/conn-propose-muxer-test.s" <<ASM
.include "libp2p.s"
.text
FUNCTION test_conn_propose_muxer
    UNWIND_END_PROLOGUE
    $jump libp2p_conn_propose_muxer
END_FUNCTION test_conn_propose_muxer
ASM
    # shellcheck disable=SC2086
    clang --target="$target" $flags -Iinclude -Ibuild/deps/asm-crypto/include \
        -Ibuild/deps/asm-quic/include -I"platform/$os" -I"asm/core/$isa" \
        -c "$out/conn-propose-muxer-test.s" -o "$out/conn-propose-muxer-test.o"
fi

case "$os:${5:-}" in
    linux:)
        # shellcheck disable=SC2086
        clang --target="$target" $flags -std=c11 -O2 -Wall -Wextra -Werror -static -fuse-ld=lld \
            "$vectors" "$out/conn-propose-muxer-test.o" "$out"/crypto-*.o "$out/quic.o" -o "$out/conn-propose-muxer-test"
        ;;
    windows:)
        # shellcheck disable=SC2086
        "/opt/llvm-mingw/bin/$mingw-clang" $flags -std=c11 -O2 -Wall -Wextra -Werror -static \
            "$vectors" "$out/conn-propose-muxer-test.o" "$out"/crypto-*.o "$out/quic.o" -o "$out/conn-propose-muxer-test.exe"
        ;;
    macos:) ;;
    macos:link)
        clang -arch "$isa" -mmacosx-version-min=11.0 -std=c11 -O2 -Wall -Wextra -Werror \
            "$vectors" "$out/conn-propose-muxer-test.o" "$out"/crypto-*.o "$out/quic.o" -Wl,-map,"$out/conn-propose-muxer-test.map" -o "$out/conn-propose-muxer-test"
        ;;
    *) exit 2 ;;
esac
