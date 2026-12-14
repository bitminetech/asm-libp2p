import Proofs.PeerFindARM64Compare

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event)
open MplexHeader (Disjoint Span subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open Discv5.Baseline (Region)
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

variable {m n : Memory} {sp slot ptr len base : Address} {e : Entry} {es : List Entry}
  {id : PeerID} {s t : State}

theorem FrameChanges.storedID (h : FrameChanges sp m n) (g : IDGrant sp ptr m)
    (stored : StoresID m ptr len id) : StoresID n ptr len id :=
  ⟨(snapshot_agree (region := ⟨ptr,48⟩) (h.away _ _ g.separate)).trans stored.bytes,
    stored.length⟩

theorem FrameChanges.record (h : FrameChanges sp m n) (r : Record sp slot m e) :
    Record sp slot n e := by
  refine ⟨(h.away _ _ r.tagApart).read32.trans r.tag, h.read _ _ r.readable,r.tagApart,?_⟩
  intro occupied
  obtain ⟨read,apart,stored,grant⟩ := r.used occupied
  refine ⟨h.read _ _ read,apart,?_,h.buffer grant⟩
  rw [(h.away _ _ apart).read64]
  exact h.storedID grant stored

theorem FrameChanges.records (h : FrameChanges sp m n) (rs : Records sp slot m es) :
    Records sp slot n es := by
  induction es generalizing slot with
  | nil => trivial
  | cons e es ih => exact ⟨h.record rs.1,ih rs.2⟩

structure Context (base : Address) (id : PeerID) (s : State) : Prop where
  live : s.status = .Running
  stack : StackGrant s.sp s.mem
  code : CodeGrant base s.sp s.mem
  queryGrant : IDGrant s.sp (s.readReg64 query) s.mem
  queryID : StoresID s.mem (s.readReg64 query) (s.readReg64 queryLength) id

theorem Context.move (c : Context base id s) (k : Preserved s t)
    (d : FrameChanges s.sp s.mem t.mem) : Context base id t := by
  refine ⟨k.status.trans c.live,?_,?_,?_,?_⟩
  · rw [k.sp]; exact d.stack c.stack
  · rw [k.sp]; exact d.code c.code
  · rw [k.sp,k.queryPtr]; exact d.buffer c.queryGrant
  · rw [k.queryPtr,k.length]; exact d.storedID c.queryGrant c.queryID

theorem Context.same (c : Context base id s) (k : Preserved s t) (mem : t.mem = s.mem) :
    Context base id t :=
  c.move k (by rw [mem]; exact FrameChanges.refl _ _)

def checkedEvents (base sp slot : Address) (events : List Event) : List Event :=
  inspectEvents base slot ++ (setupEvents base slot sp ++ events)

theorem used_slot (c : Context base id s) (pc : s.pc = site base 14)
    (more : s.readReg64 remaining ≠ 0#64)
    (r : Record s.sp (s.readReg64 cursor) s.mem e) (used : e.occupancy ≠ 0#32) :
    ∃ t events,
      CallTrace base s.sp (s.readReg64 cursor) (s.readReg64 query) e.id.length id.length events ∧
      Run base (checkedEvents base s.sp (s.readReg64 cursor) events) s t ∧
      t.pc = site base 32 ∧ LoopKept s t ∧ Changes s.sp s.mem t.mem ∧
      t.mem.read64 (s.sp + 144#64) = ByteEquality.ARM64.resultValue (equalID e.id id) := by
  have tag : slotOccupancy s ≠ 0#32 := by rw [slotOccupancy,r.tag]; exact used
  obtain ⟨run,pc',mem,k,cur,cnt⟩ := occupied_path s pc c.live c.code.self r.readable more tag
  let u := segment s occupiedSites
  have ku : LoopKept s u := ⟨k,cur,cnt⟩
  have cu := c.same k mem
  have ru : Record u.sp (u.readReg64 cursor) u.mem e := by
    rw [ku.sp,ku.slot,show u.mem = _ from mem]; exact r
  obtain ⟨read,_,stored,grant⟩ := ru.used used
  obtain ⟨t,events,trace,exec,ret,kept,changes,word⟩ :=
    compare_ids u e.id id pc' cu.live cu.stack cu.code read stored cu.queryID grant cu.queryGrant
  rw [ku.sp,ku.slot,ku.queryPtr] at trace
  rw [ku.sp,ku.slot] at exec
  rw [ku.sp,show u.mem = _ from mem] at changes
  rw [ku.sp] at word
  exact ⟨t,events,trace,run.append exec,ret,ku.trans kept,changes,word⟩

#print axioms used_slot
end Libp2p.PeerFind.ARM64
