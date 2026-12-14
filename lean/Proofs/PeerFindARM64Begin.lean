import Proofs.PeerFindARM64Load
import Proofs.PeerFindARM64Saved
import Requirements.PeerFindARM64Boundary

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event)
open MplexHeader (Disjoint Span subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open Discv5.Baseline (Region)
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

variable {base : Address} {s u t : State} {extent table : Nat} {id : PeerID} {es : List Entry}

def beginEvents (base : Address) (s : State) : List Event :=
  spillEvents base (frame s) ++ loadEvents base (s.readReg64 .x0) (s.readReg64 inputLength)

structure Loaded (base : Address) (s : State) (table : Nat) (id : PeerID)
    (es : List Entry) (t : State) : Prop where
  pc : t.pc = site base 14
  ctx : Context base id t
  sp : t.sp = frame s
  node : t.readReg64 state = s.readReg64 .x0
  queryPtr : t.readReg64 query = s.readReg64 .x1
  out : t.readReg64 savedOutput = s.readReg64 output
  cur : t.readReg64 cursor = startSlot s table
  num : (t.readReg64 remaining).toNat = es.length
  records : Records t.sp (t.readReg64 cursor) t.mem es
  mem : t.mem = savedMemory s (frame s)

theorem header_room (b : Boundary base s extent table id es) : 1344 ≤ extent := by
  have lo := b.layout.headerFits
  have hi := b.layout.tableFits
  unfold fixedStateExtent at lo
  omega

private theorem load_preserved (b : Boundary base s extent table id es)
    (pc : u.pc = site base 7) (live : u.status = s.status)
    (mem : u.mem = savedMemory s (frame s)) (sp : u.sp = frame s)
    (node : u.readReg64 .x0 = s.readReg64 .x0) (q : u.readReg64 .x1 = s.readReg64 .x1)
    (len : u.readReg64 inputLength = s.readReg64 inputLength)
    (out : u.readReg64 output = s.readReg64 output) :
    ∃ t, Run base (loadEvents base (s.readReg64 .x0) (s.readReg64 inputLength)) u t ∧
      Loaded base s table id es t := by
  have ch : FrameChanges (frame s) s.mem u.mem := by rw [mem]; exact saved_changes _ _
  have code := ch.code b.code
  obtain ⟨ready,events,pc',live',mem',sp',node',q',len',out',cur,num⟩ :=
    load_header u pc (live.trans b.live) code.self
      (by rw [len]; exact ch.read _ _ b.readLength)
      (by rw [node]; exact ch.read _ _ b.readTable)
      (by rw [node]; exact ch.read _ _ b.readCount)
  have run := run_segment ready
  rw [events,node,len] at run
  have same := ch.away _ _ b.stackState
  have room := header_room b
  have tab := (same.subspan (offset := 1328) (size := 8) (by omega)).read64
  have cnt := (same.subspan (offset := 1336) (size := 8) (by omega)).read64
  rw [node,tab,b.tableHeader] at cur
  rw [node,cnt] at num
  rw [len,(ch.away _ _ b.stackLength).read64] at len'
  refine ⟨_,run,pc',⟨live'.trans (live.trans b.live),?_,?_,?_,?_⟩,sp'.trans sp,
    node'.trans node,q'.trans q,out'.trans out,cur,?_,?_,mem'.trans mem⟩
  · rw [sp',sp,mem']; exact ch.stack b.stack
  · rw [sp',sp,mem']; exact code
  · rw [sp',sp,mem',q',q]; exact ch.buffer b.queryGrant
  · rw [mem',q',q,len']; exact ch.storedID b.queryGrant b.queryID
  · rw [num]; exact b.countHeader
  · rw [sp',sp,mem',cur]; exact ch.records b.records

theorem begin_search (b : Boundary base s extent table id es) :
    ∃ t, Run base (beginEvents base s) s t ∧ Loaded base s table id es t := by
  obtain ⟨ready,events,pc,live,mem,sp,node,q,len,out⟩ :=
    spill s b.pc b.live b.align rfl b.stack b.code
  have run := run_segment ready
  rw [events] at run
  obtain ⟨t,run',loaded⟩ := load_preserved b pc live mem sp node q len out
  exact ⟨t,run.append run',loaded⟩

#print axioms begin_search
end Libp2p.PeerFind.ARM64
