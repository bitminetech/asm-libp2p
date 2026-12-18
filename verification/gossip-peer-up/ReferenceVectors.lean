import Reference.StreamOpen
import Reference.GossipPeerUp

open Libp2p Libp2p.StreamOpen

private abbrev Log := List (Word × Word × Nat)
private def store (m : Log) (a x : Word) := (a,x,8)::m
private def put (m : Log) (a : Word) (x : Byte) := (a,x.setWidth 64,1)::m
private def value (m : Log) (a : Word) := (m.find? (·.1 == a)).map (·.2.1)
private def matchesFrame (m : Log) (a : Nat) (s : String) :=
  let bytes := s.toUTF8.data.toList.map UInt8.toNat
  let frame := [bytes.length+1] ++ bytes ++ [10]
  frame.zipIdx.all fun (x,i) => value m (word (a+i)) == some (word x)

private def sample (f mode gap room seed config width : Nat) : Bool := Id.run do
  let id : Word := if seed == 0 then 0 else if seed == 1 then 77 else -1
  let gen := if seed == 2 then 4294967295 else seed*113
  let heads := (List.range 4).map fun i => word (gen + if i == gap then 0 else 4294967296)
  let head : Word := if mode == 0 then -1 else if gap == 0 then 1 else 0
  let count : Word := if mode == 2 then 256 else word mode
  let peer : Word := word (seed%2)
  let table : StreamNew.Request := ⟨⟨4096,45,heads⟩,73728,2048,0,count,peer,head,0,1⟩
  let list : Nat := 0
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
  let request : GossipPeerUp.Request := ⟨q,6144,2,6656,width,seed%2⟩
  let clear := fun (m : Log) (base : Word) (length : Nat) =>
    (List.range (length/8)).foldl (fun log i => store log (base+word (i*8)) 0) m
  let stage := fun m (q : Request) => reference store (StreamNew.reference store 0 8 (create q))
    (StreamMsOut.reference store put 0 16 (hello q)) (StreamPropose.reference store put 0 24 offer)
    (StreamFree.reference store (fun m _ => m) _root_.id _root_.id 0 cleanup)
    (HeapFree.expected store 0 unused) 0 32 q m
  let edits := GossipPeerUp.reference store clear stage 0 request []
  let rowPeer := word (6144+184*(seed%2))
  unless value edits (rowPeer+168) == some 0 && value edits (rowPeer+176) == some 0 do return false
  let start := 6656+width*48*(seed%2)
  unless (List.range (width*6)).all (fun i => value edits (word (start+i*8)) == some 0) do return false
  unless value edits (word (start-8)) == none && value edits (word (start+width*48)) == none do return false
  let success := off != 0 && room ≥ 2
  unless value edits (rowPeer+80) == (if success then some (word gap) else none) do return false
  let result := if success then word off else 0
  unless opened q == result && value edits 32 == some result do return false
  unless value edits 3536 == (if f ≥ 2 then none else some (id+word (1+f%2))) do return false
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

def main : IO Unit := do
  let mut cases := 0
  for f in [:4] do
    for m in [:3] do
      for i in [:5] do
        for r in [:4] do
          for s in [:3] do
            for c in [:3] do
             for w in [0,1,4] do
              unless sample f m i r s c w do
                throw (IO.userError s!"gossip-peer-up mismatch {f} {m} {i} {r} {s} {c}")
              cases := cases+1
  IO.println s!"gossip-peer-up reference: {cases} cases passed"
