import Proofs.PeerFindARM64Areas

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event)
open MplexHeader (Disjoint Span subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open Discv5.Baseline (Region)
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

variable {base : Address} {s u t : State} {extent table : Nat} {id : PeerID} {es : List Entry}

open ByteEquality.ARM64 (DataAccess AccessFits)
variable {p q slot : Address} {n k : Nat} {events : List Event} {a : DataAccess}

theorem confined_cons (e : Event) (tail : List Event) :
    Confined s extent (e :: tail) ↔ (∀ a ∈ e.2, InBounds s extent a) ∧ Confined s extent tail := by
  simp [Confined]

theorem confined_append (xs ys : List Event) :
    Confined s extent (xs ++ ys) ↔ Confined s extent xs ∧ Confined s extent ys := by
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_append_left _ he),
           fun e he => h e (List.mem_append_right _ he)⟩
  · rintro ⟨l,r⟩ e h
    exact (List.mem_append.mp h).elim (l e) (r e)

theorem confined_empty : Confined s extent [] := by simp [Confined]

theorem begin_bounds (b : Boundary base s extent table id es) :
    Confined s extent (beginEvents base s) := by
  have fit : Within (s.readReg64 .x0) extent (s.readReg64 .x0) extent := by
    apply Within.start
    exact Nat.le_of_lt b.layout.endFits
  have room := header_room b
  have len : InBounds s extent ⟨s.readReg64 inputLength,8,false⟩ :=
    Or.inr (Or.inr (Or.inr ((Within.start b.lengthFit).access false)))
  have tab : InBounds s extent ⟨s.readReg64 .x0 + 1328#64,8,false⟩ :=
    Or.inr (Or.inl ((fit.part 1328 8 (by omega) (by decide)).access false))
  have cnt : InBounds s extent ⟨s.readReg64 .x0 + 1336#64,8,false⟩ :=
    Or.inr (Or.inl ((fit.part 1336 8 (by omega) (by decide)).access false))
  have first : InBounds s extent ⟨frame s,8,true⟩ := by
    simpa using stack_access b 0 (by decide) true
  simp [beginEvents,spillEvents,loadEvents,confined_cons,confined_empty,and_assoc,len,tab,cnt,first]
  exact ⟨stack_access b 8 (by decide) true,
    stack_access b 16 (by decide) true,
    stack_access b 24 (by decide) true,
    stack_access b 32 (by decide) true,
    stack_access b 40 (by decide) true,
    stack_access b 48 (by decide) true,
    stack_access b 56 (by decide) true,
    stack_access b 64 (by decide) true,
    stack_access b 72 (by decide) true,
    stack_access b 80 (by decide) true,
    stack_access b 88 (by decide) true⟩

theorem end_bounds (b : Boundary base s extent table id es) :
    Confined s extent (endEvents base s) := by
  have out : InBounds s extent ⟨s.readReg64 output,8,true⟩ :=
    Or.inr ((Within.start b.outputFit).access true)
  have first : InBounds s extent ⟨frame s,8,false⟩ := by
    simpa using stack_access b 0 (by decide) false
  simp [endEvents,storeEvents,restoreEvents,confined_cons,confined_empty,and_assoc,out,first]
  exact ⟨stack_access b 80 (by decide) false,
    stack_access b 88 (by decide) false,
    stack_access b 64 (by decide) false,
    stack_access b 72 (by decide) false,
    stack_access b 48 (by decide) false,
    stack_access b 56 (by decide) false,
    stack_access b 32 (by decide) false,
    stack_access b 40 (by decide) false,
    stack_access b 16 (by decide) false,
    stack_access b 24 (by decide) false,
    stack_access b 8 (by decide) false⟩

theorem visit_bounds {e : Entry} (b : Boundary base s extent table id es)
    (area : Within (s.readReg64 .x0) extent slot 184)
    (tr : VisitTrace base (frame s) slot (s.readReg64 .x1) id e events) :
    Confined s extent events := by
  have tag : InBounds s extent ⟨slot + 4#64,4,false⟩ :=
    Or.inr (Or.inl ((area.part 4 4 (by decide) (by decide)).access false))
  have len : InBounds s extent ⟨slot + 16#64,8,false⟩ :=
    Or.inr (Or.inl ((area.part 16 8 (by decide) (by decide)).access false))
  have setup : Confined s extent (setupEvents base slot (frame s)) := by
    simp [setupEvents,argumentEvents,confined_cons,confined_empty,and_assoc,len]
    exact ⟨stack_access b 96 (by decide) true,
      stack_access b 104 (by decide) true,
      stack_access b 112 (by decide) true,
      stack_access b 120 (by decide) true,
      stack_access b 128 (by decide) true,
      stack_access b 136 (by decide) true,
      stack_access b 144 (by decide) true⟩
  unfold VisitTrace at tr
  split at tr
  · rw [tr]
    simp [inspectEvents,advanceEvents,confined_cons,confined_empty,tag]
  · obtain ⟨inner,h,rfl⟩ := tr
    rw [confined_append,checkedEvents,confined_append,confined_append]
    refine ⟨⟨?_,setup,call_bounds b area h⟩,?_⟩
    · simp [inspectEvents,confined_cons,confined_empty,tag]
    · split <;> simp [decisionEvents,advanceEvents,foundEvents,confined_cons,confined_empty]
        <;> exact stack_access b 144 (by decide) false


theorem loop_bounds (b : Boundary base s extent table id es)
    {tail : List Entry} (room : slot.toNat + tail.length * 184 ≤ (s.readReg64 .x0).toNat + extent)
    (lo : (s.readReg64 .x0).toNat ≤ slot.toNat)
    (tr : LoopTrace base (frame s) (s.readReg64 .x1) id slot tail events) :
    Confined s extent events := by
  induction tail generalizing events slot with
  | nil =>
    rw [LoopTrace] at tr
    rw [tr]; simp [emptyEvents,confined_cons,confined_empty]
  | cons e tail ih =>
    rw [LoopTrace] at tr
    obtain ⟨first,visit,rest⟩ := tr
    rw [List.length_cons] at room
    have endFit := b.layout.endFits
    have area : Within (s.readReg64 .x0) extent slot 184 :=
      ⟨lo,by omega,by omega⟩
    have bounded := visit_bounds b area visit
    split at rest
    · rw [rest]; exact bounded
    · obtain ⟨more,h,rfl⟩ := rest
      have next : (slot + 184#64).toNat = slot.toNat + 184 := by
        rw [BitVec.toNat_add]
        exact Nat.mod_eq_of_lt (by change slot.toNat + 184 < 2^64; omega)
      rw [confined_append]
      exact ⟨bounded,ih (by rw [next]; omega) (by rw [next]; omega) h⟩

theorem Trace.confined (b : Boundary base s extent table id es)
    (tr : Trace base s table id es events) : Confined s extent events := by
  obtain ⟨loop,h,rfl⟩ := tr
  have room := b.layout.tableFits
  unfold stride at room
  have hi := b.layout.endFits
  have start : (startSlot s table).toNat = (s.readReg64 .x0).toNat + table := by
    rw [startSlot,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : table < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  rw [confined_append,confined_append]
  exact ⟨⟨begin_bounds b,loop_bounds b (by rw [start]; omega) (by rw [start]; omega) h⟩,
    end_bounds b⟩

#print axioms Trace.confined
end Libp2p.PeerFind.ARM64
