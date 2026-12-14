import Reference.GossipInReady

open Libp2p.GossipInReady

private abbrev word := BitVec.ofNat 64

private def check (stream peer : Nat) (flags : Word) (origin : Nat) (old canary : Word) : IO Unit := do
  let table := 8 * origin
  let peers := table + 5 * 368 + 88
  let st := table + stream * 368
  let pt := peers + peer * 184
  let read := fun (a : Word) =>
    let n := a.toNat
    if n == 0 then word 7680
    else if n == 1312 then word table
    else if n == 1320 then word 5
    else if n == 1328 then word peers
    else if n == 1336 then word 7
    else if n == st + 56 then word peer
    else if n == pt + 72 then flags
    else if n == pt + 88 then old
    else if n == 7688 then word st
    else canary ^^^ word (n / 8)
  let i : Input := ⟨0, 7688, read⟩
  let expected := [(word (pt + 88), word stream), (word (pt + 72), flags &&& 0xffffffffffffff8f#64)]
  unless status == 0 && i.bytes == 7680 && i.streamCount == 5 && i.peerCount == 7 &&
      i.read i.inboundAddress == old && i.updates == expected do
    throw <| IO.userError s!"inbound update mismatch for stream {stream}, peer {peer}, flags {flags}"

def main : IO Unit := do
  let mut n := 0
  for stream in [:5] do
    for peer in [:7] do
      for bits in [:8] do
        for mask in [0#64, 0xffffffffffffff8f#64, 0x900102040810200f#64] do
          for origin in [251,321,417] do
            for old in [0#64,2#64,0xffffffffffffffff#64] do
              check stream peer (mask ||| word (16 * bits)) origin old (0x8172635445362718#64 ^^^ word n)
              n := n + 1
  IO.println s!"GossipInReady Lean reference passed {n} vectors"
