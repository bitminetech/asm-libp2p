import Lean
import Reference.CtlPrune

open Libp2p Libp2p.CtlPrune

def check (p : Profile) (v : List Nat) (mode : Nat) : IO Unit := do
  let count := if mode = 7 then 0 else 6
  let now := if mode = 6 then 0xffffffffffffffe0#64 else 8192#64
  let mesh := mode != 1
  let scoring := if mode = 2 then 0#64 else 1#64
  let later := now + word v[2]!
  let prior := if mode = 3 then -1#64 else if mode = 4 then later else 5#64
  let rows (i : Nat) : Row :=
    let name : List UInt8 := if i = 3 then (List.range 256).map Nat.toUInt8
      else if i = 4 then [] else [97,0,if i = 1 then 99 else 98]
    let score : ScoreMeshLeave.Request :=
      ⟨scoring,if i = 0 then 0 else 1,if mode = 5 then 0 else 2,if mesh then 11 else 9,
        now,0,0,0,0x3ff0000000000000,0⟩
    ⟨name,⟨score,17⟩,prior⟩
  let input := ((v.drop 3).take v[0]!).map Nat.toUInt8
  let q : Request := ⟨⟨mode,input⟩,count,7123,now,scoring,rows⟩
  let (status,result) := reference p q
  unless status == 0 && target q == (if v[1]! < count then some v[1]! else none) do
    throw <| IO.userError s!"target mismatch {v} {mode}"
  for i in [:count] do
    let r := result i
    let found := v[1]! == i
    let charged := found && mesh && scoring != 0 && mode != 5
    unless r.failure == (if charged then 0x3ff0000000000000 else 0) &&
        r.member == (if mesh && !found then 11 else 9) &&
        r.mesh == (if mesh && found then 16 else 17) &&
        r.backoff == (if found && prior < later then later else prior) do
      throw <| IO.userError s!"row mismatch {v} {mode} {i}"

def main : IO Unit := do
  let lines := (include_str "cases.inc").trimAscii.toString.splitOn "\n"
  unless lines.length = 151 do throw <| IO.userError "wrong vector count"
  let jobs ← [BehaviourPenalty.Profile.arm64,BehaviourPenalty.Profile.x86_64,BehaviourPenalty.Profile.riscv64].mapM fun p => IO.asTask (do
    for line in lines do
      let v := (((line.drop 2).dropEnd 1).toString.splitOn ",").map String.toNat!
      for mode in [:8] do check p v mode)
  for job in jobs do IO.ofExcept job.get
  IO.println "PASS CtlPrune 1208 cases per profile"
