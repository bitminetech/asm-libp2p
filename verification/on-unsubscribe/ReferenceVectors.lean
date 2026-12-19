import Lean
import Reference.OnUnsubscribe

open Libp2p Libp2p.OnUnsubscribe

structure Result where
  flags : Word
  mesh : Word
  used : Word
  sends : List (Nat × Word) := []
  charges : List (Nat × Word) := []
  announced : Option Bool := none

def check (p : Profile) (n mode mask storage : Nat) : IO Unit := do
  let peers := if mode = 3 then 0 else 4
  let count := if mode = 4 then 0 else 4
  let i := if mode = 5 then 0 else 2
  let flags : Word := if mode = 2 then 12 else if mode = 6 then 15 else 13
  let name := (List.range n).map fun k => BitVec.ofNat 8 (k*137)
  let members := (List.range peers).filter fun j => mask.testBit j
  let mesh := word members.length
  let topic (j : Nat) : Topic :=
    let bytes := if mode = 1 || (j == 0 && i != 0) then
      if mode = 0 then name.dropLast else name.dropLast ++ [name.getLast?.getD 0 ^^^ 1] else name
    ⟨if j = 1 then 0 else 1, flags, bytes, if mode = 8 then 1 else 0,
      mesh, if mode = 7 then 1 else 0⟩
  let order := if n ≤ 12 then 6 else if n = 16 then 7 else if n ≤ 128 then 8 else 9
  let heap : GSAlloc.Request := ⟨8192,16,65536 - storage*2^order,0,
    fun j => if j = order ∧ storage = 1 then some 0 else none,fun _ => none⟩
  let free : HeapFree.Request := ⟨8192,16,heap.used,none,fun _ => 0,heap.next,heap.next,heap.first⟩
  let push (j : Nat) : GSPush.Request :=
    ⟨free,3072+j*184,if j = 2 then 0x100000009 else 0x200000009,3,1,2048,0,16,-1,0⟩
  let row (j : Nat) : Member :=
    let prune : PruneTo.Request :=
      ⟨⟨word (4096+456 * i),name,2,heap,push j⟩,peers,count,3072,4096,6144,j,i,8192,1001,
        if j%2 = 1 then -1 else 5⟩
    let leave : ScoreMeshLeave.Request :=
      ⟨1,1,flags &&& ~~~13,if mask.testBit j then 10 else 8,8192,0,0,0,0x3ff0000000000000,0⟩
    ⟨prune,⟨leave,mesh-word (members.filter (· < j)).length⟩⟩
  let entries := (List.range peers).map fun j =>
    GSSendSub.Request.mk (word (4096+456 * i)) name false (flags &&& ~~~13) heap (push j)
  let q : Request := ⟨name,count,topic,peers,row,8192,1001,1,
    ⟨3072,word (4096+456 * i),false,flags &&& ~~~13,73728,entries⟩⟩
  let initial : Result := { flags, mesh, used := 1 }
  let (status,r) := reference (M := Result)
    (fun _ f m => {m with flags := f})
    (fun j x m => {m with sends := (j, PruneTo.deadline x)::m.sends})
    (fun j x m => {m with mesh := (MeshRemove.reference p x).2.2.2,
                           charges := (j,(MeshRemove.reference p x).2.1)::m.charges})
    (fun x m => {m with announced := some x.subscribe})
    (fun j m => {m with used := TopicTidy.reference m.used m.flags (topic j).peers m.mesh (topic j).fanout}) q initial
  let found := mode != 1 && count > 0
  let active := found && mode != 2
  let changes := if active then members.reverse else []
  let sends := changes.map fun j => (j, if j%2 = 1 then -1#64 else 9193#64)
  let charges := changes.map fun j => (j, if mode = 6 then 0x3ff0000000000000#64 else 0#64)
  unless status == 0 && target q == (if found then some i else none) && r.sends == sends &&
    r.charges == charges && r.flags == (if active then flags &&& 2 else flags) &&
    r.mesh == (if active then 0 else mesh) && r.announced == (if active then some false else none) &&
    r.used == (if active && mode < 6 then 0 else 1) do
    throw <| IO.userError s!"unsubscribe mismatch {n} {mode} {mask} {storage}"

def main : IO Unit := do
  let tasks ← [BehaviourPenalty.Profile.arm64,BehaviourPenalty.Profile.x86_64,BehaviourPenalty.Profile.riscv64].mapM fun p => IO.asTask (do
    for n in [1,7,12,16,127,128,255,256] do
      for mode in [:9] do
        for mask in [:16] do
          for storage in [:2] do check p n mode mask storage)
  for t in tasks do IO.ofExcept t.get
  IO.println "PASS OnUnsubscribe 2304 cases per profile"
