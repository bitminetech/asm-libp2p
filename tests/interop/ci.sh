#!/bin/bash
# Run disjoint batches. Keep going after an image or pair fails so every
# implementation in this batch is attempted and its results are available.
set -euo pipefail
isa=$1
case "$2" in
  go)         set -- go-v0.46 go-v0.47 go-v0.48 ;;
  rust-early) set -- rust-v0.53 rust-v0.54 ;;
  rust-late)  set -- rust-v0.55 rust-v0.56 ;;
  javascript) set -- node-js-v1.x node-js-v2.x node-js-v3.x dotnet-v1.0 ;;
  nim)        set -- nim-v1.14 nim-v2.4 python-v0.x ;;
  other)      set -- jvm-libp2p-v1.3 c-v0.0.1 eth-p2p-z-v0.0.1 ;;
  *) echo "Unknown batch: $2" >&2; exit 2 ;;
esac
chmod +x "build/linux-$isa/node"
status=0
for impl do
    if ! tests/interop/build-images.sh "$isa" "$RUNNER_TEMP" "$impl"; then
        status=1
        continue
    fi
    for transport in tcp quic-v1; do
        TRANSPORT="$transport" tests/interop/run.sh "$isa" "$impl" |
            tee "interop-${transport%-v1}-$isa-$impl.txt" || status=1
    done
done
exit "$status"
