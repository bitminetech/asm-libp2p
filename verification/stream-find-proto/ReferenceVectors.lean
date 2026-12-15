import Reference.StreamFindProto

open Libp2p.StreamFindProto

private def payload (j : Nat) : UInt8 := UInt8.ofNat (32 + (j * 197) % 224)

private def row (n : Nat) (bound : n ≤ 128) (diff : Nat) (change : Bool) : Entry :=
  let data : ByteArray := ⟨Array.ofFn fun j : Fin 128 =>
    if j.val ≥ n then 165 else if change && j.val == diff then payload j.val ^^^ 1 else payload j.val⟩
  ⟨data,n,by simpa [data,ByteArray.size] using bound⟩

def main : IO Unit := do
  let mut cases := 0
  for skip in [0,1,2,7] do
    for h : length in [:136 - skip] do
      let n := min 128 (max 1 length)
      have fit : n ≤ 128 := Nat.min_le_left _ _
      let buf : ByteArray := ⟨Array.ofFn fun j : Fin 136 =>
        if j.val < skip then 90 else if j.val < skip + length then payload (j.val - skip)
        else if j.val = skip + length then 10 else 90⟩
      have ok : skip + length + 1 ≤ buf.size := by
        simp [buf,ByteArray.size]
        have lim : length < 136 - skip := h.upper
        omega
      let good := row n fit 0 false
      for count in [0,1,3,64] do
        for mode in [:4] do
          let diff := if mode = 0 then n-1 else if mode = 1 then 0 else n/2
          let bad := row n fit diff true
          let entries := (List.range count).map fun i =>
            if mode = 3 ∨ (mode = 1 ∧ i+1 = count) ∨ (mode = 2 ∧ i = count/2) then good else bad
          let q : Request := ⟨2008+64*136,2008,entries,buf,skip,length,ok⟩
          let expected := if count = 0 ∨ mode = 0 ∨ length ≠ n then sentinel else
            BitVec.ofNat 64 (if mode = 1 then count-1 else if mode = 2 then count/2 else 0)
          unless reference q = expected do
            throw (IO.userError s!"lookup mismatch {skip} {length} {count} {mode}")
          cases := cases + 1
  unless cases = 8544 do throw (IO.userError "incomplete protocol vectors")
  IO.println s!"REFERENCE PASS {cases} stream protocol vectors"
