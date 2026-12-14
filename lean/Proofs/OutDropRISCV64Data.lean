import Proofs.OutDropRISCV64Schedule

noncomputable section

namespace Libp2p.OutDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (region_contains_offset patchWord applyPeerWrites)
open MplexHeader.RISCV64 (physicalApart)

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Placement} {s t u : Machine} {i j : Fin 30}

open Copy.RISCV64 (DataAccess)

def Allowed (c : Call) (a : DataAccess) : Prop :=
  ∀ i < a.width, Authorized c (a.address + BitVec.ofNat 64 i) a.write

theorem allowedSlot (e : Entry c p s) (k : Fin 10) (w : Bool) :
    Allowed c ⟨c.slot k.val,8,w⟩ := fun i hi => .inl (slotSpan e.frameValid k i hi)

theorem allowedInput (e : Entry c p s) : Allowed c ⟨c.input,8,false⟩ :=
  fun i hi => .inr (.inl (region_contains_offset _ e.argumentValid i hi))

theorem allowedLength (e : Entry c p s) : Allowed c ⟨c.state,8,false⟩ :=
  fun i hi => .inr (.inr (spanHeader e.bufferValid i hi))

theorem allowedBefore (e : Entry c p s) (a : DataAccess) (mem : a ∈ c.prefix.flatMap Event.data) :
    Allowed c a := by
  unfold Call.prefix at mem
  split at mem
  · change a ∈ [⟨c.input,8,false⟩,⟨c.state,8,false⟩] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact allowedInput e
    · exact allowedLength e
  split at mem
  · change a ∈ [⟨c.input,8,false⟩,⟨c.state,8,false⟩] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact allowedInput e
    · exact allowedLength e
  · change a ∈ [⟨c.input,8,false⟩,⟨c.state,8,false⟩,
      ⟨c.slot 7,8,true⟩,⟨c.slot 8,8,true⟩,⟨c.slot 9,8,true⟩,⟨c.slot 0,8,true⟩,⟨c.slot 1,8,true⟩,
      ⟨c.slot 2,8,true⟩,⟨c.slot 3,8,true⟩,⟨c.slot 4,8,true⟩,⟨c.slot 5,8,true⟩] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact allowedInput e
    · exact allowedLength e
    · exact allowedSlot e 7 true
    · exact allowedSlot e 8 true
    · exact allowedSlot e 9 true
    · exact allowedSlot e 0 true
    · exact allowedSlot e 1 true
    · exact allowedSlot e 2 true
    · exact allowedSlot e 3 true
    · exact allowedSlot e 4 true
    · exact allowedSlot e 5 true

theorem allowedAfter (e : Entry c p s) (a : DataAccess) (mem : a ∈ c.suffix.flatMap Event.data) :
    Allowed c a := by
  unfold Call.suffix at mem
  split at mem
  · rename_i valid
    change a ∈ [⟨c.slot 7,8,false⟩,⟨c.slot 8,8,false⟩,⟨c.state,8,true⟩,⟨c.slot 9,8,false⟩] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact allowedSlot e 7 false
    · exact allowedSlot e 8 false
    · exact fun i hi => .inr ⟨valid, .inl (headerSpan e i hi)⟩
    · exact allowedSlot e 9 false
  · simp at mem

theorem allowedMiddle (e : Entry c p s) (a : DataAccess) (mem : a ∈ c.middleAccess) : Allowed c a := by
  unfold Call.middleAccess at mem
  split at mem
  · rename_i valid
    have within : Copy.RISCV64.AccessWithin c.copyInputs c.output a := by
      simp only [Copy.RISCV64.callAccess, Copy.RISCV64.callAccessPlan, plan valid] at mem
      rcases List.mem_append.mp mem with desc | body
      · exact Copy.RISCV64.validationAccess_within (descriptorReads e) a desc
      · exact Copy.RISCV64.fullPayloadAccess_within
          ⟨c.payloadRegion, by simp [Call.copyInputs], inputSpan e valid⟩ (destinationSpan e valid) a body
    unfold Copy.RISCV64.AccessWithin at within
    intro i hi
    unfold Authorized
    split at within
    · rename_i written
      rw [if_pos written]
      exact .inr ⟨valid,.inr (within i hi)⟩
    · rename_i read
      rw [if_neg read]
      obtain ⟨r, member, span⟩ := within
      exact (copyInputInside e r member (span i hi)).imp_right Or.inr
  · simp at mem

theorem allowed (e : Entry c p s) {events : List Event} (trace : Trace c events) :
    ∀ event ∈ events, ∀ a ∈ event.data, Allowed c a := by
  intro event mem a ha
  have member : a ∈ events.flatMap Event.data := List.mem_flatMap.mpr ⟨event,mem,ha⟩
  rw [trace.2] at member
  simp only [List.mem_append] at member
  exact member.elim (fun h => h.elim (allowedBefore e a) (allowedMiddle e a)) (allowedAfter e a)

end Libp2p.OutDrop.RISCV64
