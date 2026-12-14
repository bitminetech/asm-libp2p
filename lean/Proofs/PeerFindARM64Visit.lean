import Proofs.PeerFindARM64Records

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event)
open MplexHeader (Disjoint Span subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open Discv5.Baseline (Region)
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

def VisitTrace (base sp slot ptr : Address) (id : PeerID) (e : Entry)
    (events : List Event) : Prop :=
  if e.occupancy = 0#32 then events = inspectEvents base slot ++ advanceEvents base
  else ∃ inner, CallTrace base sp slot ptr e.id.length id.length inner ∧
    events = checkedEvents base sp slot inner ++ (decisionEvents base sp ++
      if equalID e.id id then foundEvents base else advanceEvents base)

def Decision (s t : State) (base : Address) (found : Bool) : Prop :=
  if found then
    t.pc = site base 40 ∧ t.readReg64 .x0 = s.readReg64 cursor - s.readReg64 state
  else t.pc = site base 14 ∧ t.readReg64 cursor = s.readReg64 cursor + 184#64 ∧
    t.readReg64 remaining = s.readReg64 remaining - 1#64

variable {base sp slot ptr : Address} {id : PeerID} {e : Entry} {s t : State}

theorem VisitTrace.unique {a b : List Event}
    (x : VisitTrace base sp slot ptr id e a) (y : VisitTrace base sp slot ptr id e b) :
    a = b := by
  unfold VisitTrace at x y
  split at x
  · rename_i vacant
    rw [if_pos vacant] at y; exact x.trans y.symm
  · rename_i used
    rw [if_neg used] at y
    obtain ⟨u,tu,rfl⟩ := x
    obtain ⟨v,tv,rfl⟩ := y
    rw [tu.unique tv]

theorem VisitTrace.bound {events : List Event} (h : VisitTrace base sp slot ptr id e events) :
    events.length ≤ 395 := by
  unfold VisitTrace at h
  split at h
  · rw [h]; simp [inspectEvents,advanceEvents]
  · obtain ⟨inner,trace,rfl⟩ := h
    have k := trace.bound e.id.lengthFits
    split <;> simp only [checkedEvents,setupEvents,argumentEvents,inspectEvents,
      decisionEvents,foundEvents,advanceEvents,List.length_append,List.length_cons,List.length_nil] <;>
      omega

theorem decide_comparison (c : Context base id s) (used : e.occupancy ≠ 0#32)
    (pc : t.pc = site base 32) (k : LoopKept s t) (d : Changes s.sp s.mem t.mem)
    (word : t.mem.read64 (s.sp + 144#64) = ByteEquality.ARM64.resultValue (equalID e.id id)) :
    ∃ u, Run base (decisionEvents base s.sp ++
      if equalID e.id id then foundEvents base else advanceEvents base) t u ∧
      Preserved s u ∧ Changes s.sp s.mem u.mem ∧ Decision s u base (qualifies id e) := by
  have ct := c.move k.toPreserved d.toFrameChanges
  have read := ct.stack.reads 144 (by decide)
  have align := (MplexHeader.ARM64.sp_alignment _).mpr ct.stack.aligned
  rw [← k.sp] at word
  have ok : qualifies id e = equalID e.id id := by simp [qualifies,used]
  rw [ok]
  cases h : equalID e.id id
  · rw [h] at word
    obtain ⟨run,next,mem,keep,cur,num⟩ := miss_path t pc ct.live ct.code.self read align word
    rw [k.sp] at run
    refine ⟨_,run,k.toPreserved.trans keep,?_,next,?_,?_⟩
    · rw [mem]; exact d
    · rw [cur,k.slot]
    · rw [num,k.count]
  · rw [h] at word
    obtain ⟨run,next,mem,keep,offset⟩ := hit_path t pc ct.live ct.code.self read align word
    rw [k.sp] at run
    refine ⟨_,run,k.toPreserved.trans keep,?_,next,?_⟩
    · rw [mem]; exact d
    · rw [offset,k.slot,k.statePtr]

theorem visit (c : Context base id s) (pc : s.pc = site base 14)
    (more : s.readReg64 remaining ≠ 0#64) (r : Record s.sp (s.readReg64 cursor) s.mem e) :
    ∃ t events, VisitTrace base s.sp (s.readReg64 cursor) (s.readReg64 query) id e events ∧
      Run base events s t ∧ Preserved s t ∧ Changes s.sp s.mem t.mem ∧
      Decision s t base (qualifies id e) := by
  by_cases vacant : e.occupancy = 0#32
  · obtain ⟨run,next,mem,k,cur,num⟩ :=
      vacant_path s pc c.live c.code.self r.readable more (r.tag.trans vacant)
    refine ⟨_,_,?_,run,k,?_,?_⟩
    · rw [VisitTrace,if_pos vacant]
    · rw [mem]; exact Changes.refl _ _
    · have no : qualifies id e = false := by simp [qualifies,vacant]
      rw [no]; exact ⟨next,cur,num⟩
  · obtain ⟨t,inner,trace,run,ret,k,d,w⟩ := used_slot c pc more r vacant
    obtain ⟨u,decideRun,kept,delta,decision⟩ := decide_comparison c vacant ret k d w
    refine ⟨u,_,?_,run.append decideRun,kept,delta,decision⟩
    rw [VisitTrace,if_neg vacant]
    exact ⟨inner,trace,rfl⟩

#print axioms visit
#print axioms VisitTrace.bound
end Libp2p.PeerFind.ARM64
