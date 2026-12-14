import Proofs.PeerFindARM64Visit
import Proofs.PeerFind

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event)
open MplexHeader (Disjoint Span subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open Discv5.Baseline (Region)
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

def LoopTrace (base sp ptr : Address) (id : PeerID) :
    Address → List Entry → List Event → Prop
  | _, [], events => events = emptyEvents base
  | slot, e :: es, events => ∃ first, VisitTrace base sp slot ptr id e first ∧
      if qualifies id e then events = first
      else ∃ tail, LoopTrace base sp ptr id (slot + 184#64) es tail ∧ events = first ++ tail

variable {base sp ptr slot : Address} {id : PeerID} {es : List Entry} {s t : State}

theorem LoopTrace.unique {a b : List Event} (x : LoopTrace base sp ptr id slot es a)
    (y : LoopTrace base sp ptr id slot es b) : a = b := by
  induction es generalizing slot a b with
  | nil => exact x.trans y.symm
  | cons e es ih =>
    rw [LoopTrace] at x y
    obtain ⟨v,hv,k⟩ := x
    obtain ⟨w,hw,j⟩ := y
    have eq := hv.unique hw
    subst w
    by_cases found : qualifies id e = true
    · rw [if_pos found] at k j
      exact k.trans j.symm
    · rw [if_neg found] at k j
      obtain ⟨u,hu,rfl⟩ := k
      obtain ⟨r,hr,rfl⟩ := j
      rw [ih hu hr]

theorem LoopTrace.bound {events : List Event} (x : LoopTrace base sp ptr id slot es events) :
    events.length ≤ 395 * es.length + 2 := by
  induction es generalizing slot events with
  | nil =>
    rw [LoopTrace] at x
    rw [x]; simp [emptyEvents]
  | cons e es ih =>
    rw [LoopTrace] at x
    obtain ⟨v,hv,k⟩ := x
    have n := hv.bound
    rw [List.length_cons]
    split at k
    · rw [k]; omega
    · obtain ⟨u,hu,rfl⟩ := k
      have m := ih hu
      rw [List.length_append]; omega

private theorem next_count (a : Address) (n : Nat) (eq : a.toNat = n + 1) :
    (a - 1#64).toNat = n := by
  rw [BitVec.toNat_sub]
  have lt := a.isLt
  change (2^64 - 1 + a.toNat) % 2^64 = n
  omega

theorem search_run (c : Context base id s) (pc : s.pc = site base 14)
    (rs : Records s.sp (s.readReg64 cursor) s.mem es)
    (num : (s.readReg64 remaining).toNat = es.length)
    (offset : Nat) (pos : s.readReg64 cursor = s.readReg64 state + BitVec.ofNat 64 offset) :
    ∃ t events, LoopTrace base s.sp (s.readReg64 query) id (s.readReg64 cursor) es events ∧
      Run base events s t ∧ t.pc = site base 40 ∧ Preserved s t ∧ Changes s.sp s.mem t.mem ∧
      t.readReg64 .x0 = BitVec.ofNat 64 (search id offset es).1 := by
  induction es generalizing s offset with
  | nil =>
    have zero : s.readReg64 remaining = 0#64 := by
      apply BitVec.eq_of_toNat_eq; exact num
    obtain ⟨run,ret,mem,k,z⟩ := empty_path s pc c.live c.code.self zero
    refine ⟨_,_,?_,run,ret,k,?_,z⟩
    · rw [LoopTrace]
    · rw [mem]; exact Changes.refl _ _
  | cons e es ih =>
    rw [List.length_cons] at num
    have more : s.readReg64 remaining ≠ 0#64 := by
      intro z; rw [z] at num; simp at num
    obtain ⟨u,first,trace,run,k,d,dec⟩ := visit c pc more rs.1
    by_cases hit : qualifies id e = true
    · rw [Decision,if_pos hit] at dec
      refine ⟨u,first,?_,run,dec.1,k,d,?_⟩
      · rw [LoopTrace]
        exact ⟨first,trace,by rw [if_pos hit]⟩
      · rw [search]; simp only [if_pos hit,dec.2,pos,BitVec.add_comm (s.readReg64 state),
          BitVec.add_sub_cancel]
    · rw [Decision,if_neg hit] at dec
      obtain ⟨next,cur,count⟩ := dec
      have rest : Records u.sp (u.readReg64 cursor) u.mem es := by
        rw [k.sp,cur]; exact d.toFrameChanges.records rs.2
      have numb : (u.readReg64 remaining).toNat = es.length := by
        rw [count]; exact next_count _ _ num
      have loc : u.readReg64 cursor = u.readReg64 state + BitVec.ofNat 64 (offset + stride) := by
        rw [cur,k.statePtr,pos,BitVec.ofNat_add,BitVec.add_assoc]; rfl
      obtain ⟨t,tail,trail,run',ret,k',d',out⟩ :=
        ih (c.move k d.toFrameChanges) next rest numb (offset + stride) loc
      rw [k.sp,k.queryPtr,cur] at trail
      rw [k.sp] at d'
      refine ⟨t,_,?_,run.append run',ret,k.trans k',d.trans d',?_⟩
      · rw [LoopTrace]
        refine ⟨first,trace,?_⟩
        rw [if_neg hit]
        exact ⟨tail,trail,rfl⟩
      · simpa only [search,if_neg hit] using out

#print axioms search_run
#print axioms LoopTrace.unique
#print axioms LoopTrace.bound
end Libp2p.PeerFind.ARM64
