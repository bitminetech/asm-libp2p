import Lean
import Reference.FanoutMaintain

open Libp2p Libp2p.FanoutMaintain

def check (v : List Nat) (mode : Nat) : IO Unit := do
  let n := v[1]!
  let c := v[2]!
  let degree := if mode = 0 then 0 else if mode = 1 then 1 else if mode = 2 then 1+n/2 else n+2
  let stale := 4 ≤ mode && mode ≤ 6
  let keep := !stale && mode != 7
  let count := n+3
  let key : Shuffle.Key := Vector.ofFn fun i => (c+13*i.val*i.val+59*i.val).toUInt8
  let now := if mode = 3 then 3#64 else word (17+c+n)
  let rows (i : Nat) : Candidates.Row :=
    ⟨1,2,if i = n+2 then 0xffffffffffffffff else 0,
      if i = n+1 || (mode = 7 && i = n) then 0xbff0000000000000
        else if i = n then 0x7ff8000000000000 else 0x8000000000000000,
      if i ≥ n then 13 else 9,0⟩
  let q : Request := ⟨count,64*(1+c%3),degree,0,now,now-(if stale then 11 else 10),10,1,
    if mode = 5 then 1 else 0,if mode = 4 then 0 else word count,
    if mode = 6 then 1 else 0,key,word (2^64-1-c),rows⟩
  let (status,used,size,counter,after) := reference q
  let retainedIds := if keep then [n] else []
  let draw := !stale && degree > retainedIds.length
  let choices := if draw then (v.drop 3).take (min n (degree-retainedIds.length)) else []
  let chosen := retainedIds ++ choices
  unless status == 0 && used == (if mode = 4 then 0 else 1) && size == word chosen.length &&
      counter == word (2^64-1-c + (if draw then n-1 else 0)) do
    throw <| IO.userError s!"header mismatch {v} {mode}"
  for i in [:q.count] do
    unless (after i).membership == (if chosen.contains i then 13 else 9) do
      throw <| IO.userError s!"flags mismatch {v} {mode} {i}"

def main : IO Unit := do
  let lines := (include_str "cases.inc").trimAscii.toString.splitOn "\n"
  unless lines.length = 102 do throw <| IO.userError "wrong vector count"
  let jobs ← (List.range 8).mapM fun mode => IO.asTask (do
    for line in lines do
      let v := (((line.drop 2).dropEnd 1).toString.splitOn ",").map String.toNat!
      check v mode)
  for job in jobs do IO.ofExcept job.get
  IO.println "PASS FanoutMaintain 816 cases"
