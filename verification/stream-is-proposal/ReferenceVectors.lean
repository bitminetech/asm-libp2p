import Reference.StreamIsProposal

open Libp2p.StreamIsProposal

private def payload (j : Nat) : UInt8 := UInt8.ofNat (32 + (j * 197) % 224)

private def row (cap n : Nat) (bound : n ≤ cap) (diff : Nat) (change : Bool) : Entry :=
  let data : ByteArray := ⟨Array.ofFn fun j : Fin cap =>
    if j.val ≥ n then 165 else if change && j.val == diff then payload j.val ^^^ 1 else payload j.val⟩
  ⟨data,n,by simpa [data,ByteArray.size] using bound⟩

def main : IO Unit := do
  let mut cases := 0
  for skip in [0,1,2,7] do
    for h : length in [:136 - skip] do
      let buf : ByteArray := ⟨Array.ofFn fun j : Fin 136 =>
        if j.val < skip then 90 else if j.val < skip + length then payload (j.val - skip)
        else if j.val = skip + length then 10 else 90⟩
      have ok : skip + length + 1 ≤ buf.size := by
        simp [buf,ByteArray.size]
        have lim : length < 136 - skip := h.upper
        omega
      for cap in [16,128] do
        let n := min cap (max 1 length)
        have fit : n ≤ cap := Nat.min_le_left _ _
        for mode in [:4] do
          let diff := if mode = 0 then n-1 else if mode = 1 then 0 else n/2
          let entry := row cap n fit diff (mode != 3)
          let q : Request := ⟨entry,buf,skip,length,ok⟩
          let expected : Word := if mode = 3 ∧ length = n then 1 else 0
          unless reference q = expected do
            throw (IO.userError s!"comparison mismatch {skip} {length} {cap} {mode}")
          cases := cases + 1
  unless cases = 4272 do throw (IO.userError "incomplete protocol vectors")
  IO.println s!"REFERENCE PASS {cases} stream proposal vectors"
