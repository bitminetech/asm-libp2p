import Proofs.QEvDropRISCV64Schedule

noncomputable section

namespace Libp2p.QEvDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open QEvent.RISCV64 (Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (region_contains_offset patchWord applyPeerWrites)
open MplexHeader.RISCV64 (physicalApart)

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Placement} {s t u : Machine} {i j : Fin 33}


open Copy.RISCV64 (DataAccess AccessWithin)

theorem readState (e : Entry c p s) {a : Address} {n : Nat} (span : Span c.state a n) :
    accessAllowed c p ⟨a,n,false⟩ :=
  .inr ⟨.inr span, fun k hk => (e.leafGrants s (.refl p s)).ordinaryOutput _ (span k hk)⟩

theorem copyAllowed (e : Entry c p s) (a : DataAccess) (member : a ∈ copyAccesses c) :
    accessAllowed c p a := by
  let size := byteCount (remaining c.records c.accepted)
  let output : Region := ⟨c.queue partOffset, size⟩
  have limit := e.valid.1
  have total := count_conservation c.records c.accepted
  have bounded : removed c.records c.accepted + size ≤ capacity := Nat.le_trans (Nat.le_of_eq total) limit
  have fit : size < 2^64 := by unfold capacity at bounded; omega
  have inside {x : Address} (h : output.Contains x) : c.state.Contains x := by
    have addr : (c.queue partOffset).toNat = c.events.toNat + partOffset :=
      Copy.RISCV64.addr_offset_nat (by have := e.stateFits; omega)
    change (c.queue partOffset).toNat ≤ x.toNat ∧ x.toNat < (c.queue partOffset).toNat + size at h
    change c.events.toNat ≤ x.toNat ∧ x.toNat < c.events.toNat + (partOffset + capacity)
    rw [addr] at h
    omega
  have valid : output.Valid := by
    change (c.queue partOffset).toNat + size ≤ 2^64
    have := e.stateFits
    rw [Call.queue,Copy.RISCV64.addr_offset_nat (by omega)]
    omega
  change a ∈ Copy.RISCV64.validationAccess (wordJob c) (c.slot 0) ++
    Copy.RISCV64.fullPayloadAccess (c.queue (partOffset + removed c.records c.accepted))
      (c.queue partOffset) (BitVec.ofNat 64 size) at member
  rcases List.mem_append.mp member with header | body
  · have fits : (c.slot 0).toNat + 48 ≤ 2^64 := by
      rw [show c.slot 0 = c.frameBase by simp [Call.slot]]
      have : c.frameBase.toNat + 80 ≤ 2^64 := e.frameValid
      omega
    have reads := Copy.RISCV64.descriptorSpans (arg := c.slot 0)
      (inputs := [⟨c.slot 0,48⟩]) (by simp) fits
      (stack_slot c 0 (by decide) (frame_aligned e.stackAligned e.stackFits))
    have access := Copy.RISCV64.validationAccess_within (output := c.frame) reads a header
    unfold AccessWithin at access
    left
    split at access
    · exact access
    · obtain ⟨r,hr,span⟩ := access
      obtain rfl := List.mem_singleton.mp hr
      rw [show c.slot 0 = c.frameBase by simp [Call.slot]] at span
      intro k hk
      exact ⟨(span k hk).1,Nat.lt_of_lt_of_le (span k hk).2 (Nat.add_le_add_left (by decide : 48 ≤ 80) _)⟩
  · have access : AccessWithin [c.state] output a := by
      refine Copy.RISCV64.fullPayloadAccess_within ?_ ?_ a body
      · refine ⟨c.state, by simp, ?_⟩
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
        exact stateSpan e.stateValid _ (by omega)
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
        exact fun k hk => region_contains_offset output valid k hk
    unfold AccessWithin at access
    right
    split at access
    · rename_i writing
      refine ⟨by rw [if_pos writing]; exact .inr access,fun k hk => ?_⟩
      exact (e.leafGrants s (.refl p s)).ordinaryOutput _ (inside (access k hk))
    · rename_i reading
      obtain ⟨r,hr,span⟩ := access
      obtain rfl := List.mem_singleton.mp hr
      exact ⟨by rw [if_neg reading]; exact .inr span, fun k hk =>
        (e.leafGrants s (.refl p s)).ordinaryOutput _ (span k hk)⟩

def Covered (c : Call) (p : Placement) (events : List Event) : Prop :=
  ∀ a ∈ events.flatMap Event.accesses, accessAllowed c p a

theorem Covered.append {xs ys : List Event} (h : Covered c p xs) (g : Covered c p ys) :
    Covered c p (xs ++ ys) := by
  intro a ha
  rw [List.flatMap_append] at ha
  exact (List.mem_append.mp ha).elim (h a) (g a)

theorem scanAllowed (e : Entry c p s) (cursor n : Nat) (rs : Events)
    (fits : cursor + byteCount rs ≤ capacity)
    (widths : ∀ r ∈ rs, 16 ≤ r.length ∧ r.length % 8 = 0) :
    Covered c p ((scanTrace c cursor rs n).map Sum.inl) := by
  induction rs generalizing n cursor with
  | nil => cases n <;> simp [scanTrace,Covered,Event.accesses,wrapperEvent]
  | cons r rs ih =>
    cases n with
    | zero => simp [scanTrace,Covered,Event.accesses,wrapperEvent]
    | succ n =>
      have width := (widths r (by simp)).1
      rw [byteCount] at fits
      rw [scanTrace,List.map_append]
      refine Covered.append ?_ (ih _ _ (by omega) (fun v hv => widths v (by simp [hv])))
      intro a ha
      simp [Event.accesses,wrapperEvent] at ha
      subst a
      exact readState e (stateSpan e.stateValid _ (by omega))

theorem allowed (e : Entry c p s) {xs : List Copy.RISCV64.Event} (h : middleTrace c xs) :
    ∀ event ∈ trace c xs, ∀ a ∈ event.accesses, accessAllowed c p a := by
  have covers : Covered c p (trace c xs) := by
    rw [trace,List.map_append,List.map_append]
    refine ((((Covered.append ?_ (scanAllowed e 0 c.accepted c.records (by simpa using e.valid.1)
      e.valid.2)).append ?_).append ?_).append ?_)
    · intro a ha
      simp [setupTrace,Event.accesses,wrapperEvent] at ha
      rcases ha with rfl | rfl | rfl
      · exact .inl (slotSpan (n := 8) e.frameValid 72 (by decide))
      · exact .inr ⟨.inl (inputSpan e),fun k hk => e.ordinaryInput _ (inputSpan e k hk)⟩
      · exact readState e (stateSpan e.stateValid 16 (by decide))
    · intro a ha
      change a ∈ ([⟨c.queue 16,8,true⟩,⟨c.slot 0,8,true⟩,⟨c.slot 8,8,true⟩,⟨c.slot 16,8,true⟩,
        ⟨c.slot 24,8,true⟩,⟨c.slot 32,8,true⟩,⟨c.slot 40,8,true⟩] : List DataAccess) at ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inr ⟨.inl (countSpan e),fun k hk => (e.leafGrants s (.refl p s)).ordinaryOutput _
          (stateSpan e.stateValid 16 (by decide : 16 + 8 ≤ partOffset + capacity) k hk)⟩
      all_goals exact .inl (slotSpan (n := 8) e.frameValid _ (by decide))
    · intro a ha
      rw [List.flatMap_map] at ha
      change a ∈ xs.flatMap Prod.snd at ha
      rw [h.2] at ha
      exact copyAllowed e a ha
    · intro a ha
      simp [returnTrace,Event.accesses,wrapperEvent] at ha
      subst a
      exact .inl (slotSpan (n := 8) e.frameValid 72 (by decide))
  exact fun event he a ha => covers a (List.mem_flatMap.mpr ⟨event,he,ha⟩)

end Libp2p.QEvDrop.RISCV64
