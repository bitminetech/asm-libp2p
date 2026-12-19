import Lean
import Reference.FanoutList

open Libp2p Libp2p.FanoutList

def check (v : List Nat) (mode : Nat) : IO Unit := do
  let n := v[1]!
  let c := v[2]!
  let degree := [0,n/2,n+1,n][mode]!
  let previous : Word := if mode = 3 then 1 else 0
  let key : Shuffle.Key := Vector.ofFn fun i => (c+13*i.val*i.val+59*i.val).toUInt8
  let now := word (17+c+n)
  let rows (i : Nat) : Candidates.Row :=
    ⟨1,2,0,if i%2 = 0 && i < 2*n then 0 else 0xbff0000000000000,
      if mode = 3 && i = 1 then 5 else 1,0⟩
  let q : Request := ⟨2*n+2,64*(1+c%3),degree,0,now,previous,key,word (2^64-1-c),rows⟩
  let (status,last,size,counter,after,peers) := reference q
  let chosen := if mode = 3 then [1] else
    ((v.drop 3).take (min n degree)).map (fun j => 2*j)
  unless status == 0 && last == now && size == word chosen.length &&
      counter == word (2^64-1-c + (if mode = 3 then 0 else n-1)) do
    throw <| IO.userError s!"header mismatch {v} {mode}"
  let order := (List.range q.count).filter (fun i => chosen.contains i)
  unless peers.map BitVec.toNat == order do throw <| IO.userError s!"list mismatch {v} {mode}"
  for i in [:q.count] do
    unless (after i).membership == (if chosen.contains i then 5 else 1) do
      throw <| IO.userError s!"flags mismatch {v} {mode} {i}"

def main : IO Unit := do
  let lines := (include_str "cases.inc").trimAscii.toString.splitOn "\n"
  unless lines.length = 102 do throw <| IO.userError "wrong vector count"
  let jobs ← (List.range 4).mapM fun mode => IO.asTask (do
    for line in lines do
      let v := (((line.drop 2).dropEnd 1).toString.splitOn ",").map String.toNat!
      check v mode)
  for job in jobs do IO.ofExcept job.get
  IO.println "PASS FanoutList 408 cases"
