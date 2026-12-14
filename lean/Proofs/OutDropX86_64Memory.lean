import Proofs.VarintLengthX86_64Concurrency
import Requirements.OutDropX86_64Equal
import Proofs.CopyX86_64Equal
import Proofs.MplexHeaderX86_64

namespace Libp2p.OutDrop.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)
open VarintPut.X86_64 (Observation)

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem slotSpan (s : Cpu) (i : Fin 11) {a : Val} (h : Span (slot s i.val) 8 a) :
    Span (frame s) 88 a := subspan (offset := 8*i.val) (by have := i.isLt; omega) h

theorem slotsApart (s : Cpu) (i j : Fin 11) (different : i ≠ j) :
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

def writeSlot (s : Cpu) (m : Mem) (i : Fin 10) : Mem :=
  m.writeSize .q (slot s i.val) (savedWord s i)

theorem foldAgree (s : Cpu) (m : Mem) (is : List (Fin 10)) {p : Val} {n : Nat}
    (apart : Disjoint p n (frame s) 88) : Agree (is.foldl (writeSlot s) m) m p n := by
  induction is generalizing m with
  | nil => exact fun _ _ => rfl
  | cons i rest ih =>
    exact fun a inSpan =>
      (ih (writeSlot s m i) a inSpan).trans
        ((show Agree m m p n from fun _ _ => rfl).writeWord
          (fun addr here word => apart addr here
            (slotSpan s ⟨i.val, by have := i.isLt; omega⟩ word)) a inSpan)

theorem savedAgree {base : Val} (s : Cpu) {p : Val} {n : Nat}
    (apart : Disjoint p n (frame s) 88) : Agree (savedFrame base s) s.mem p n :=
  (foldAgree s s.mem savedWords apart).writeWord (fun a pos hit =>
    let ⟨i, bound, eq⟩ := hit
    apart a pos ⟨i, by omega, eq⟩)

theorem recall_other (s : Cpu) (m : Mem) (is : List (Fin 10)) (i : Fin 10)
    (skip : i ∉ is) :
    (is.foldl (writeSlot s) m).readSize .q (slot s i.val) = m.readSize .q (slot s i.val) := by
  induction is generalizing m with
  | nil => rfl
  | cons j rest ih =>
    have notEq : (⟨i.val, by omega⟩ : Fin 11) ≠ ⟨j.val, by omega⟩ :=
      fun eq => skip (List.mem_cons.mpr (Or.inl (Fin.ext (congrArg (fun x : Fin 11 => x.val) eq))))
    rw [List.foldl_cons, ih _ (fun h => skip (List.mem_cons_of_mem _ h))]
    exact readWord_disjoint m _ _ _ (slotsApart s _ _ notEq)

theorem recall_once (base : Val) (s : Cpu) (before after : List (Fin 10))
    (i : Fin 10) (form : savedWords = before ++ i :: after) (noLater : i ∉ after)
    (positive : i.val ≠ 0) :
    (savedFrame base s).readSize .q (slot s i.val) = savedWord s i := by
  unfold savedFrame
  have zeroSlot : frame s = slot s (0 : Fin 11).val := (BitVec.add_zero _).symm
  have distinct : (⟨i.val, by omega⟩ : Fin 11) ≠ 0 := fun eq => positive (congrArg (fun x : Fin 11 => x.val) eq)
  rw [readWord_disjoint _ _ _ _ (zeroSlot.symm ▸ slotsApart s _ 0 distinct),
    form, List.foldl_append, List.foldl_cons]
  change (after.foldl (writeSlot s) _).readSize .q _ = _
  rw [recall_other _ _ _ _ noLater]
  exact VarintLength.X86_64.read_write_word _ _ _

theorem descriptor (base : Val) (s : Cpu) :
    Copy.X86_64.readJob (calleeState base s) =
      ⟨1, 0, 768, s.mem.readSize .q (input s), 0, BitVec.ofNat 64 (length s-count s)⟩ := by
  have point (i : Fin 6) :
      (calleeState base s).mem.readSize .q
        ((calleeState base s).regs.rdi + BitVec.ofNat 64 (8*i.val)) =
      savedWord s ⟨i.val+1, by have := i.isLt; omega⟩ := by
    have addr : (calleeState base s).regs.rdi + BitVec.ofNat 64 (8*i.val) =
        slot s (i.val+1) := by
      change slot s 1 + BitVec.ofNat 64 (8*i.val) = _
      unfold slot
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega
    rw [addr]
    change (savedFrame base s).readSize .q _ = _
    have ordered : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide +kernel
    rcases ordered i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact recall_once base s [8,9] [2,3,4,5,6] 1 rfl (by decide) (by decide)
    · exact recall_once base s [8,9,1] [3,4,5,6] 2 rfl (by decide) (by decide)
    · exact recall_once base s [8,9,1,2] [4,5,6] 3 rfl (by decide) (by decide)
    · exact recall_once base s [8,9,1,2,3] [5,6] 4 rfl (by decide) (by decide)
    · exact recall_once base s [8,9,1,2,3,4] [6] 5 rfl (by decide) (by decide)
    · exact recall_once base s [8,9,1,2,3,4,5] [] 6 rfl (by decide) (by decide)
  have w0 : (calleeState base s).mem.readSize .q ((calleeState base s).regs.rdi + 0) = 1 := point 0
  have w8 : (calleeState base s).mem.readSize .q ((calleeState base s).regs.rdi + 8) = 0 := point 1
  have w16 : (calleeState base s).mem.readSize .q ((calleeState base s).regs.rdi + 16) = 768 := point 2
  have w24 : (calleeState base s).mem.readSize .q ((calleeState base s).regs.rdi + 24) =
      s.mem.readSize .q (input s) := point 3
  have w32 : (calleeState base s).mem.readSize .q ((calleeState base s).regs.rdi + 32) = 0 := point 4
  have w40 : (calleeState base s).mem.readSize .q ((calleeState base s).regs.rdi + 40) =
      BitVec.ofNat 64 (length s-count s) := point 5
  unfold Copy.X86_64.readJob
  dsimp only
  rw [w0,w8,w16,w24,w32,w40]

theorem payloadNat {base : Val} {s : Cpu} (e : Entry base s) :
    (state s + 8#64).toNat = (state s).toNat + 8 := by
  rw [BitVec.toNat_add]
  change ((state s).toNat + 8) % 2^64 = _
  exact Nat.mod_eq_of_lt (by have := e.stateFits; omega)

theorem payloadSpan {base : Val} {s : Cpu} (e : Entry base s) {a : Nat}
    (inside : Copy.Within (state s + 8#64).toNat capacity a) :
    Span (state s) (8+capacity) (BitVec.ofNat 64 a) := by
  have fits : a < 2^64 := by
    rw [payloadNat e] at inside
    unfold Copy.Within at inside
    have := e.stateFits
    omega
  let i := a - (state s + 8#64).toNat
  refine subspan (offset := 8) (size := capacity) (by omega) ⟨i, by unfold i Copy.Within at *; omega, ?_⟩
  have eq : a = (state s + 8#64).toNat + i := by unfold i Copy.Within at *; omega
  rw [eq, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem slotNat {base : Val} {s : Cpu} (e : Entry base s) (i : Fin 11) :
    (slot s i.val).toNat = s.regs.rsp.toNat - 80 + 8*i.val := by
  have bound := e.stackFits
  have small := i.isLt
  unfold slot frame
  rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (show 80#64 ≤ s.regs.rsp from bound.1)]
  change (s.regs.rsp.toNat - 80 + (BitVec.ofNat 64 (8*i.val)).toNat) % 2^64 = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8*i.val < 2^64)]
  exact Nat.mod_eq_of_lt (by omega)

theorem liftCopy {base : Val} {s t : Cpu} {events : List Observation} {stop : Val}
    {sites : List Copy.X86_64.Site} (run : Copy.X86_64.Observed (callee base) stop sites events s t) :
    Retires base events s t := by
  induction run with
  | done => exact .done _
  | next pc live _ fetch _ ih => exact .next (.copy _ pc live fetch) ih

end Libp2p.OutDrop.X86_64
