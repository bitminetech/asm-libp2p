import Lean
import Reference.MeshRemove

open Libp2p Libp2p.MeshRemove

private def values : Array UInt64 := #[
  0, 1, 2, 3, 0xfffffffffffff, 0x10000000000000, 0x10000000000001,
  0x1e60000000000000, 0x1ff0000000000000, 0x3fefffffffffffff,
  0x3ff0000000000000, 0x3ff0000000000001, 0x4000000000000000,
  0x5ff0000000000000, 0x7fefffffffffffff, 0x7ff0000000000000,
  0x7ff0000000000001, 0x7ff8000000000001 ]

private def nextWord (x : UInt64) := x * 6364136223846793005 + 1442695040888963407

private def check (p : Profile) (h a b old : UInt64) (gate : Nat := 0) : IO UInt64 := do
  let q : ScoreMeshLeave.Request := ⟨if gate == 1 || gate == 4 then 0 else 2, if gate == 2 then 0 else -1,
    if gate == 3 then 1 else 3, old.toBitVec ||| 2,
    if gate == 5 then 19 else 20, if gate == 6 then -1 else 9, 10,
    a.toBitVec, b.toBitVec, old.toBitVec⟩
  let mesh := if gate == 4 then 1 else b ||| 1
  let (status, result, flags, count) := reference p ⟨q,mesh.toBitVec⟩
  unless flags == (old &&& 0xfffffffffffffffd).toBitVec && count == (mesh-1).toBitVec do
    throw <| IO.userError "unexpected membership or count"
  unless status == 0 do throw <| IO.userError "unexpected status"
  return (h ^^^ result.toNat.toUInt64) * 1099511628211

private def runProfile (p : Profile) (expected : UInt64) : IO Unit := do
  let mut h : UInt64 := 14695981039346656037
  let mut words := #[]
  for w in values do words := (words.push w).push (w ||| 0x8000000000000000)
  for gate in [:7] do
    h ← check p h 0 values[10]! values[10]! gate
  for a in words do
    for b in words do
      for old in words do h ← check p h a b old
  let mut seed : UInt64 := 78
  for _ in [:100000] do
    let a := nextWord seed
    let b := nextWord a
    seed := nextWord b
    h ← check p h a b seed
  unless h == expected do
    throw <| IO.userError s!"mismatch {h}, expected {expected}"

def main : IO Unit := do
  let jobs ← [runProfile .arm64 0x15e129d93c2de09d, runProfile .x86_64 0x95e129d93c2de09d,
    runProfile .riscv64 0xe89a7d094dd42f8d].mapM fun job => IO.asTask job
  for job in jobs do IO.ofExcept job.get
  IO.println "PASS MeshRemove 146663 reference cases per profile"
