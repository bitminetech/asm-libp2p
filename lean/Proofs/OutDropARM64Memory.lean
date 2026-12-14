import Requirements.OutDropARM64
import Proofs.MplexHeaderARM64
import Proofs.CopyARM64Equal

namespace Libp2p.OutDrop.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree)
open QEvent.ARM64 (x1 x2)
open VarintLength.ARM64 (read64_after_write64 write8_allPerm write8_perm)

set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

theorem slotSpan (s : State) (i : Fin 12) {a : Addr} (h : Span (slot s i.val) 8 a) :
    Span (frame s) 96 a := subspan (offset := 8*i.val) (by have := i.isLt; omega) h

theorem slotsApart (s : State) (i j : Fin 12) (different : i ≠ j) :
    Disjoint (slot s i.val) 8 (slot s j.val) 8 := by
  rintro a ⟨u, hu, xu⟩ ⟨v, hv, xv⟩
  have eq : frame s + BitVec.ofNat 64 (8*i.val+u) =
      frame s + BitVec.ofNat 64 (8*j.val+v) := by
    simpa only [slot, BitVec.ofNat_add, BitVec.add_assoc] using xu.symm.trans xv
  have ns := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp eq)
  have bi := i.isLt
  have bj := j.isLt
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8*i.val+u < 2^64 by omega),
    Nat.mod_eq_of_lt (show 8*j.val+v < 2^64 by omega)] at ns
  exact different (Fin.ext (by omega))

def writeSlot (s : State) (m : Memory) (i : Fin 11) : Memory :=
  m.write64 (slot s i.val) (savedWord s i)

theorem foldAgree (s : State) (m : Memory) (is : List (Fin 11))
    {p : Addr} {n : Nat} (safe : Disjoint p n (frame s) 96) :
    Agree (is.foldl (writeSlot s) m) m p n := by
  induction is generalizing m with
  | nil => exact fun _ _ => rfl
  | cons i is ih =>
    exact (ih _).trans
      (Agree.write64 (fun _ _ => rfl)
        (fun a h w => safe a h (slotSpan s ⟨i.val, by have := i.isLt; omega⟩ w)))

theorem savedAgree (s : State) (is : List (Fin 11)) {p : Addr} {n : Nat}
    (safe : Disjoint p n (frame s) 96) : Agree (savedFrame s is) s.mem p n :=
  foldAgree s s.mem is safe

theorem foldPerm (s : State) (m : Memory) (is : List (Fin 11)) :
    (is.foldl (writeSlot s) m).perm = m.perm := by
  induction is generalizing m with
  | nil => rfl
  | cons i is ih =>
    exact (ih _).trans (by funext a; simp only [writeSlot, Memory.write64, write8_perm])

theorem savedPerm (s : State) (is : List (Fin 11)) :
    (savedFrame s is).perm = s.mem.perm :=
  foldPerm s s.mem is

theorem savedRead (s : State) (is : List (Fin 11)) (a : Addr) (n : Nat)
    (read : s.mem.canRead a n = true) : (savedFrame s is).canRead a n = true := by
  suffices ∀ (m : Memory), m.canRead a n = true →
      (is.foldl (writeSlot s) m).canRead a n = true from this _ read
  induction is with
  | nil => exact fun _ h => h
  | cons i is ih =>
    intro m h
    exact ih _ (MplexHeader.ARM64.Memory.write64_canRead _ _ _ _ _ h)

theorem savedWrite (s : State) (is : List (Fin 11)) (a : Addr) (n : Nat) :
    (savedFrame s is).canWrite a n = s.mem.canWrite a n := by
  suffices ∀ (m : Memory), (is.foldl (writeSlot s) m).canWrite a n = m.canWrite a n from this _
  induction is with
  | nil => exact fun _ => rfl
  | cons i is ih =>
    intro m
    exact (ih _).trans (by simp only [writeSlot, Memory.write64, Memory.canWrite, write8_allPerm])

theorem recall_other (s : State) (m : Memory) (is : List (Fin 11)) (i : Fin 11)
    (absent : i ∉ is) : Agree (is.foldl (writeSlot s) m) m (slot s i.val) 8 := by
  induction is generalizing m with
  | nil => exact fun _ _ => rfl
  | cons j is ih =>
    have apart : (⟨i.val, by have := i.isLt; omega⟩ : Fin 12) ≠ ⟨j.val, by have := j.isLt; omega⟩ := by
      intro same
      have eq : i = j := Fin.ext (congrArg (fun v : Fin 12 => v.val) same)
      exact absent (by simp [eq])
    exact (ih _ (fun h => absent (List.mem_cons_of_mem _ h))).trans
      (Agree.write64 (fun _ _ => rfl) (slotsApart s _ _ apart))

theorem recall_once (s : State) (before after : List (Fin 11)) (i : Fin 11)
    (absent : i ∉ after) :
    (savedFrame s (before ++ i :: after)).read64 (slot s i.val) = savedWord s i := by
  rw [savedFrame, List.foldl_append, List.foldl_cons]
  exact (recall_other s _ after i absent).read64.trans (read64_after_write64 _ _ _)

theorem descriptor (base : Addr) (s : State) :
    Copy.ARM64.readJob (calleeState base s) =
      ⟨1, 0, 768, s.mem.read64 (input s), 0, update s⟩ := by
  have point (i : Fin 6) :
      (calleeState base s).mem.read64
        ((calleeState base s).readReg64 .x0 + BitVec.ofNat 64 (8*i.val)) =
      savedWord s ⟨i.val+2, by have := i.isLt; omega⟩ := by
    have addr : (calleeState base s).readReg64 .x0 + BitVec.ofNat 64 (8*i.val) =
        slot s (i.val+2) := by
      change slot s 2 + BitVec.ofNat 64 (8*i.val) = _
      unfold slot
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega
    rw [addr]
    change (savedFrame s savedJob).read64 _ = _
    have ordered : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide +kernel
    rcases ordered i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact recall_once s [0,1,9,10] [3,4,5,6,7] 2 (by decide)
    · exact recall_once s [0,1,9,10,2] [4,5,6,7] 3 (by decide)
    · exact recall_once s [0,1,9,10,2,3] [5,6,7] 4 (by decide)
    · exact recall_once s [0,1,9,10,2,3,4] [6,7] 5 (by decide)
    · exact recall_once s [0,1,9,10,2,3,4,5] [7] 6 (by decide)
    · exact recall_once s [0,1,9,10,2,3,4,5,6] [] 7 (by decide)
  have w0 : Copy.ARM64.descriptorWord (calleeState base s) 0 = 1 := point 0
  have w1 : Copy.ARM64.descriptorWord (calleeState base s) 8 = 0 := point 1
  have w2 : Copy.ARM64.descriptorWord (calleeState base s) 16 = 768 := point 2
  have w3 : Copy.ARM64.descriptorWord (calleeState base s) 24 = s.mem.read64 (input s) := point 3
  have w4 : Copy.ARM64.descriptorWord (calleeState base s) 32 = 0 := point 4
  have w5 : Copy.ARM64.descriptorWord (calleeState base s) 40 = update s := point 5
  unfold Copy.ARM64.readJob
  rw [w0, w1, w2, w3, w4, w5]

theorem frame_nat (s : State) (fit : 96 ≤ s.sp.toNat) :
    (frame s).toNat = s.sp.toNat - 96 :=
  BitVec.toNat_sub_of_le (show 96#64 ≤ s.sp from fit)

theorem slot_nat {base : Addr} {s : State} (e : Entry base s) (i : Fin 12) :
    (slot s i.val).toNat = s.sp.toNat - 96 + 8*i.val := by
  unfold slot
  rw [BitVec.toNat_add, frame_nat s e.stackFits, BitVec.toNat_ofNat]
  have sp := s.sp.isLt
  have iBound := i.isLt
  have width : 8*i.val < 2^64 := by omega
  rw [Nat.mod_eq_of_lt width]
  exact Nat.mod_eq_of_lt (by have := e.stackFits; omega)

theorem stackAligned {base : Addr} {s : State} (e : Entry base s) :
    (frame s).toNat % 16 = 0 := by
  rw [frame_nat s e.stackFits]
  have := e.stackFits
  have := e.stackAlign
  omega

theorem payload_nat {base : Addr} {s : State} (e : Entry base s) :
    (state s + 8#64).toNat = (state s).toNat + 8 := by
  rw [BitVec.toNat_add]
  change ((state s).toNat + 8) % 2^64 = _
  exact Nat.mod_eq_of_lt (by have := e.stateFits; omega)

theorem payloadByte {base : Addr} {s : State} (e : Entry base s) {a : Nat}
    (h : Copy.Within (state s + 8#64).toNat capacity a) :
    ∃ i : Fin capacity, BitVec.ofNat 64 a = state s + 8#64 + BitVec.ofNat 64 i.val := by
  rw [payload_nat e] at h
  let i := a - ((state s).toNat + 8)
  have eq : (state s).toNat + 8 + i = a := by unfold Copy.Within at h; dsimp [i]; omega
  refine ⟨⟨i, by unfold Copy.Within at h; dsimp [i]; omega⟩, ?_⟩
  change BitVec.ofNat 64 a = state s + 8#64 + BitVec.ofNat 64 i
  calc
    _ = BitVec.ofNat 64 ((state s).toNat + 8 + i) := congrArg _ eq.symm
    _ = _ := by simp [BitVec.ofNat_add]

theorem descImage {base : Addr} {s : State} (e : Entry base s) (is : List (Fin 11)) :
    Copy.ARM64.ImageLoaded (callee base) (savedFrame s is) := by
  intro i
  obtain ⟨alignment, exec, word⟩ := e.copyImage i
  have keep := (savedAgree s is e.copyFrame).subspan
    (offset := 4*i.val) (size := 4) (by have := i.isLt; omega)
  exact ⟨alignment, keep.canExec.trans exec, keep.read32.trans word⟩

theorem wrapperImage {base : Addr} {s : State} (e : Entry base s) (is : List (Fin 11)) :
    HasImage base (savedFrame s is) := by
  intro i
  obtain ⟨alignment, exec, word⟩ := e.image i
  have keep := (savedAgree s is e.wrapperFrame).subspan
    (offset := 4*i.val) (size := 4) (by have := i.isLt; omega)
  exact ⟨alignment, keep.canExec.trans exec, keep.read32.trans word⟩

end Libp2p.OutDrop.ARM64
