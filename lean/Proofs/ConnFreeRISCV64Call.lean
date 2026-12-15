import Proofs.ConnFreeRISCV64Nested
import Proofs.ConnFreeRISCV64Finish

noncomputable section
namespace Libp2p.ConnFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem resume (e : Boundary c p s) (h : Staged c p s t)
    (st : HeapFree.RISCV64.Stable p t u)
    (pc : u.regs.get? .PC = some c.leaf.caller)
    (mem : u.mem = (HeapFree.RISCV64.result c.leaf p t).mem) :
    Live c p s u 13 ∧ loadWord p u c.frame = c.caller ∧
    u.mem = (result c p s).mem ∧ Footprint c p s u := by
  have foot := HeapFree.RISCV64.footprint (boundary e h) mem
  have all : Footprint c p s u := by
    intro a out
    rw [foot a (fun _ x => out _ (.inl x)),h.mem]
    exact outside e _ out
  refine ⟨⟨h.stable.callee st,?_,pc⟩,?_,?_,all⟩
  · intro i hi
    have fit : image.length ≤ executableExtent := by decide +kernel
    have text := region_contains_offset _ e.textValid i (Nat.lt_of_lt_of_le hi fit)
    have same := all (p.physical (c.base+word i)) (fun _ z => e.apart _ z _ (.inl text))
    change (u.mem[(p.physical (c.base+word i)).toNat]?).getD 0 = _
    rw [same]
    exact e.image i hi
  · refine Eq.trans ?_ (savedLink e)
    unfold loadWord
    apply mapped_equal
    intro i hi
    have away (x : Address) (hx : c.leaf.owned x) :
        p.physical (address c.frame i) ≠ p.physical x := by
      intro eq
      have same := e.injective _ _ (.inr (frameByte e hi)) (.inl hx) eq
      exact e.disjoint _ hx (same ▸ frameByte e hi)
    change (u.mem[(p.physical (address c.frame i)).toNat]?).getD 0 =
      ((saved c p s).mem[(p.physical (address c.frame i)).toNat]?).getD 0
    rw [foot _ away,h.mem]
  · rw [mem]
    exact HeapFree.RISCV64.sameWrites p c.state h.mem (HeapFree.reference c.q.heap)

theorem verified (e : Boundary c p s) :
    ∃ t, Run c p s t ∧ Stable p s t ∧ t.regs.get? .PC = some c.caller ∧
      t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧
      t.regs.get? .x10 = some 0#64 ∧ t.mem = (result c p s).mem ∧ Footprint c p s t := by
  obtain ⟨x,first,h⟩ := enter e
  have bd := boundary e h
  obtain ⟨y,heap,st,pc,sp,_,zero,mem⟩ := HeapFree.RISCV64.verified bd
  obtain ⟨l,link,eq,foot⟩ := resume e h st pc mem
  obtain ⟨z,last,stable,ret,stack,ra,status,m⟩ := finish e l sp zero link
  refine ⟨z,⟨x,y,first,bd,heap,last⟩,stable,ret,stack,ra,status,m.trans eq,?_⟩
  intro a out
  rw [m]
  exact foot a out

theorem bound (run : Run c p s t) : (events c).length ≤ 946 := by
  obtain ⟨_,_,_,bd,_⟩ := run
  have lim := HeapFree.RISCV64.bound bd
  simp only [events,List.length_append,show (before c).length = 13 from rfl,
    show (afterCall c).length = 3 from rfl]
  omega

theorem safe (e : Boundary c p s) (run : Run c p s t) : Safe c := by
  obtain ⟨_,_,_,bd,_⟩ := run
  refine ⟨?_,HeapFree.RISCV64.safe bd⟩
  intro o ho a n h
  simp [before,afterCall] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at h
  all_goals obtain ⟨rfl,rfl⟩ := h
  all_goals first | exact .inl ⟨rfl,.inl rfl⟩ | exact .inl ⟨rfl,.inr (.inl rfl)⟩ |
    exact .inl ⟨rfl,.inr (.inr (.inl rfl))⟩ | exact .inl ⟨rfl,.inr (dataOK e)⟩ |
    exact .inl ⟨rfl,.inr (countOK e)⟩ | exact .inr ⟨rfl,rfl⟩

end Libp2p.ConnFree.RISCV64
