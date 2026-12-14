import Reference.MsProtoPut
open Libp2p.MsProtoPut

def main : IO Unit := do
  let mut cases := 0
  for n in [0:129] do
    for off in [0:8] do
      for salt in [0:4] do
        let bytes := (List.range n).map fun i => BitVec.ofNat 8
          (if salt = 0 ∧ i+1 = n then 10 else (off+i)*37 + salt*71 + n)
        let q : Request := ⟨off, bytes⟩
        let wire := reference q
        let init := Array.replicate 144 (BitVec.ofNat 8 (0x75 + salt))
        let output := layout (fun (a : Array Byte) p b => a.setIfInBounds p.toNat b)
          (fun a p v => (List.range 8).foldl (fun t i =>
            t.setIfInBounds (p.toNat+i) ((v >>> (i*8)).setWidth 8)) a) 0 q init
        unless output[0]! == BitVec.ofNat 8 wire.length &&
            (output.extract 1 8).toList == List.replicate 7 0 &&
            (output.extract 8 (8 + wire.length)).toList == wire &&
            output.extract (8 + wire.length) 144 == init.extract (8 + wire.length) 144 do
          throw <| IO.userError "multistream output and EthLib disagree"
        cases := cases + 1
  IO.println s!"MsProtoPut reference passed {cases} cases"
