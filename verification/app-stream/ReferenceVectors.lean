import Reference.AppStream

open Libp2p

private def check (table : Libp2p.Stream.Geometry) (offset header kind flags handle expected : Nat) : IO Unit := do
  let readWord := fun i => BitVec.ofNat 64 (if i = offset then header else
      if i = offset + 24 then flags else if i = offset + 32 then kind else 0)
  let found := AppStream.lookup table readWord (BitVec.ofNat 64 handle)
  unless found = expected do
    throw (IO.userError s!"handle {handle}: expected offset {expected}, got {found}")

def main : IO Unit := do
  let mut count := 0
  let gens := [0, 1, 2^31, 2^32 - 1]
  for index in [0:4] do
    let offset := 2008 + min index 2 * 368
    for generation in gens do
      for wanted in gens do
        for live in [0, 1, 2^32 - 1] do
          for kind in [0, 1, 2, 3, 4, 2^32 + 3, 2^64 - 1] do
            for flags in [0, 127, 128, 129, 255, 256, 2^63, 2^64 - 1] do
              let expect := if index < 3 ∧ generation = wanted ∧ live ≠ 0 ∧ kind = 3 ∧
                  flags.testBit 7 then offset else 0
              check ⟨2008, 3⟩ offset (live * 2^32 + generation) kind flags (wanted * 2^32 + index) expect
              count := count + 1
  check ⟨2008, 3⟩ (2008 + 2*368) (2^64-1) (2^64-1) (2^64-1) (2^64-1) 0
  let last := 4048 + (1048576 - 1) * 368
  let handle := (2^32 - 1) * 2^32 + 1048576 - 1
  for h in [handle, handle + 1, handle - 1, 2^64 - 1] do
    check ⟨4048, 1048576⟩ last (2^64-1) 3 128 h (if h = handle then last else 0)
  unless count + 5 = 10757 do throw (IO.userError "incomplete AppStream vector set")
  IO.println s!"REFERENCE PASS {count + 5} application stream vectors"
