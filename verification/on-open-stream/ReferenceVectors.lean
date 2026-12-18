import Reference.OnOpenStream

open Libp2p Libp2p.StreamOpen
namespace OOVectors
open Libp2p.OnOpenStream (failure)

private abbrev Log := List (Word × Word × Nat)
private def store (m : Log) (a x : Word) := (a,x,8)::m
private def put (m : Log) (a : Word) (x : Byte) := (a,x.setWidth 64,1)::m
private def value (m : Log) (a : Word) := (m.find? (·.1 == a)).map (·.2.1)
private def matchesFrame (m : Log) (a : Nat) (s : String) :=
  let bytes := s.toUTF8.data.toList.map UInt8.toNat
  let frame := [bytes.length+1] ++ bytes ++ [10]
  frame.zipIdx.all fun (x,i) => value m (word (a+i)) == some (word x)

private def sample (f mode gap room seed route space : Nat) : Bool := Id.run do
  let config := 3
  let id : Word := if seed == 0 then 0 else if seed == 1 then 77 else -1
  let gen := if seed == 2 then 4294967295 else seed*113
  let heads := (List.range 4).map fun i => word (gen + if i == gap then 0 else 4294967296)
  let head : Word := if mode == 0 then -1 else if gap == 0 then 1 else 0
  let count : Word := if mode == 2 then 256 else word mode
  let peer : Word := word (seed%2)
  let table : StreamNew.Request := ⟨⟨4096,45,heads⟩,73728,2048,0,count,peer,head,0,1⟩
  let list := if config == 3 then 9232 else 0
  let flags := word (2*(f%2) + 1024*(f/2))
  let target : Word := if list == 0 then 2 else 3
  let tag : Word := if list == 0 then 0 else id
  let n := if list == 0 then config+1 else 1
  let off := if mode == 2 || gap == 4 then 0 else 4096+gap*368
  let h := fun (taken bytes : Nat) =>
    (⟨8192,16,65536-64*(room-taken),bytes,
      fun k => if k == 6 && room > taken then some (128*taken) else none,
      fun pos => if pos+128 < room*128 then some (pos+128) else none⟩ : GSAlloc.Request)
  let app := "/my/proto/0.1"
  let offer : StreamPropose.Request := ⟨h 1 (if list == 0 then 16 else 15),off,some 8208,20,list,0,
    if config ≥ 1 then 1 else 0, if config ≥ 2 then 1 else 0,app.toUTF8.data.toList.map UInt8.toBitVec⟩
  let free := fun (blk : Option HeapFree.Block) (used : Nat) =>
    (⟨8192,16,used,blk,fun _ => 6,fun _ => none,fun _ => none,fun _ => none⟩ : HeapFree.Request)
  let used := 65536-room*64
  let unused := free (if list == 0 then none else some ⟨1024,8⟩) used
  let rpc := free none used
  let reset : StreamReset.Request := ⟨rpc,if room == 1 then [free (some ⟨0,6⟩) 65536] else [],off,3⟩
  let cleanup : StreamFree.Request := ⟨reset,rpc,unused,2048,0,4096,4,6144,2,0,peer,-1,head,
    if room == 0 then -1 else 8208, if room == 0 then 0 else 20, word ((gen+1)%4294967296),
    count+1,head,head,0,0,0⟩
  let q : Request := ⟨table,flags,id,target,tag,word list,word n,h 0 20,offer,cleanup,unused⟩
  let hq : HeapAlloc.Request := ⟨8192,16,used-(if route == 5 then 0 else 256),136,
    fun k => if k == 8 && route != 5 then some 1024 else if k == 6 && room > 0 then some 0 else none,
    fun _ => none⟩
  let offset := if space == 2 then 32 else 24
  let handle := word (7*4294967296 + if route == 1 then 2 else seed%2)
  let peerHead := word ((if route == 2 then 2 else 1)*4294967296 + if route == 3 then 8 else 7)
  let phase := if route == 4 then 5 else 6
  let x : OnOpenStream.Request :=
    ⟨handle,tag,1,⟨6144,2⟩,fun _ => peerHead,word (phase*4294967296+123),hq,q,
      offset+seed*8+(if space == 0 then 24 else 32),offset,seed*8⟩
  let attempt := fun m (r : Request) => reference store (StreamNew.reference store 0 8 (create r))
    (StreamMsOut.reference store put 0 16 (hello r)) (StreamPropose.reference store put 0 24 r.offer)
    (StreamFree.reference store (fun m _ => m) _root_.id _root_.id 0 r.cleanup)
    (HeapFree.expected store 0 r.unused) 0 32 r m
  let src := fun i => if i == 0 then UInt8.ofNat app.length else
    (app.toUTF8.data[i-8]?).filter (fun _ => decide (8 ≤ i)) |>.getD 0
  let copy := fun (m : Log) (j : Copy.Job) =>
    let out := Copy.runJob src j 0 9232
    (List.range j.count).foldl (fun l k => put l (word (9232+k)) (out.2 (9232+k)).toBitVec) m
  let edits := OnOpenStream.reference (fun m a => HeapAlloc.expected store 0 40 a m)
    copy attempt (fun m reason => failure store 80000 x reason m) x []
  let success := route == 0 && off != 0 && room ≥ 2
  let result := if success then word off else 0
  if !success && space != 0 then
    let p := word (80000+offset+seed*8)
    unless value edits 80016 == some (word (seed*8+32)) && value edits p == some 32 &&
        value edits (p+8) == some 12 && value edits (p+16) == some tag &&
        value edits (p+24) == some (if route > 0 && route < 5 then 6 else 4) do return false
  else
    unless value edits 80016 == none do return false
  if route > 0 && route < 5 then return value edits 40 == none && value edits 32 == none
  if route == 5 then return value edits 40 == some 0 && value edits 32 == none
  unless value edits 40 == some 9232 && opened q == result && value edits 32 == some result do return false
  unless (List.range 136).all (fun i => i < 8 && !success ||
      value edits (word (9232+i)) == some (word (src i).toNat)) do return false
  unless value edits 3536 == (if f ≥ 2 then none else some (id+word (1+f%2))) do return false
  if !success && list != 0 then
    unless value edits 9216 == some 4294967304 do return false
  if off == 0 then return outcome q == .noSlot
  let row := word off
  unless value edits (row+16) == some (if f ≥ 2 then 0 else id) &&
      value edits (row+24) == some 3 && value edits (row+48) == some tag &&
      value edits (row+352) == some target && value edits (row+288) == some (word list) &&
      value edits (row+296) == some (word n) do return false
  unless value edits row == some (word ((gen+1)%4294967296 + if success then 4294967296 else 0)) &&
      value edits 3568 == some (if success then word gap else head) &&
      value edits 3576 == some (if success then count+1 else count) do return false
  if room == 0 then return outcome q == .noHeader
  unless matchesFrame edits 8232 "/multistream/1.0.0" do return false
  if room == 1 then return outcome q == .noProposal && value edits 8192 == some 4294967302
  let proto := if list == 0 then s!"/meshsub/1.{config+1}.0" else app
  return outcome q == .opened && matchesFrame edits 8360 proto

end OOVectors

def main : IO Unit := do
  let mut cases := 0
  for f in [:4] do
    for m in [:3] do
      for i in [:5] do
        for r in [:4] do
          for s in [:3] do
            for route in [:6] do
              for space in [:3] do
                unless OOVectors.sample f m i r s route space do
                  throw (IO.userError s!"on-open-stream mismatch {f} {m} {i} {r} {s} {route} {space}")
                cases := cases+1
  IO.println s!"on-open-stream reference: {cases} cases passed"
