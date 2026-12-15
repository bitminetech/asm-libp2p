import Proofs.SeenDropTailRISCV64Start
import Requirements.SeenDropTailRISCV64Equal
noncomputable section
namespace Libp2p.SeenDropTail.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}





theorem away (e : Boundary c p s) (h : Ready c p s t) (a : Address)
    (diff : ∀ x, c.owned x → a ≠ p.physical x) : t.mem[a.toNat]? = s.mem[a.toNat]? := by
  rw [h.2.2.2.2.2,storeWord,ShellPollSet.RISCV64.patchWord_outside]
  intro j hj eq
  exact diff _ ⟨j,hj,rfl⟩ (eq.trans (e.contiguous _ rfl j hj).symm)

theorem enter (e : Boundary c p s) (nz : c.q.used ≠ 0) (h : Ready c p s t) :
    IdxDel.RISCV64.Boundary c.inner p t := by
  have d := e.inner nz
  have st := h.1
  have pre : Stable p (put s .PC (c.base+24)) s := by
    refine ⟨?_,rfl,rfl,rfl,rfl,RAMFrame.refl _ _⟩
    intro r keep
    exact (read_put_other _ _ _ _ (by intro eq; subst r; contradiction)).symm
  have through := pre.trans st
  have same (a : Address) (diff : ∀ x, c.owned x → p.physical a ≠ p.physical x) :
      (p.view t).byteAt a = (p.view s).byteAt a :=
    congrArg (fun v : Option (BitVec 8) => v.getD 0) (away e h _ diff)
  refine ⟨d.valid,d.layout,?_,?_,?_,(st.registers .x1 rfl).trans e.returnPtr,h.2.1,?_,
    d.textValid,?_,?_,d.even,d.returnEven,d.returnOutside,d.resumeExecutable,
    fun _ l => d.multiplyProfile _ (through.trans l),fun _ l => d.profile _ (through.trans l),
    fun _ l => d.fetch _ (through.trans l),fun _ l => d.read _ (through.trans l),
    fun _ l => d.readUnmasked _ (through.trans l),fun _ l => d.dataProfile _ (through.trans l),
    fun _ l => d.write _ (through.trans l),d.contiguous,d.ordinary,d.injective,d.apart⟩
  · exact h.2.2.1.trans ((read_put_other _ _ _ _ (by decide)).symm.trans d.statePointer)
  · exact h.2.2.2.1.trans ((read_put_other _ _ _ _ (by decide)).symm.trans d.queryPointer)
  · exact h.2.2.2.2.1.trans ((read_put_other _ _ _ _ (by decide)).symm.trans d.tablePointer)
  · rw [st.registers .x2 rfl]
    exact e.stack
  · exact fun j hj => (same _ (e.bodyApart j hj)).trans (e.body j hj)
  · refine transfer d.valid d.data e.separate ?_ ?_ same
    · exact fun x hx => mapped_equal 8 (fun j hj => same _ (hx j hj))
    · intro x hx
      exact congrArg (fun v : BitVec 32 => v.setWidth 32)
        (mapped_equal (v:=p.view t) (w:=p.view s) (a:=x) 4 (fun j hj => same _ (hx j hj)))

open IdxDel (repair erase pos)
open IdxDel.RISCV64 (storeCell storeEq)

theorem eraseEq (p : Mapping) (q : IdxDel.Request) (a : Word) (eq : t.mem = s.mem) :
    (IdxDel.reference q (storeCell p) a t).mem = (IdxDel.reference q (storeCell p) a s).mem := by
  have repairEq (xs : List IdxDel.Entry) (i k : Nat) (m n : Machine) (h : m.mem = n.mem) :
      (repair q (storeCell p) a i k m xs).mem = (repair q (storeCell p) a i k n xs).mem := by
    induction xs generalizing i k m n with
    | nil => exact storeEq h _ _ _
    | cons x xs ih =>
      rw [repair,repair]
      split
      · exact ih _ _ _ _ (storeEq h _ _ _)
      · exact ih _ _ _ _ h
  suffices run : ∀ xs i, (erase q (storeCell p) a i t xs).mem =
      (erase q (storeCell p) a i s xs).mem from run q.entries 0
  intro xs
  induction xs with
  | nil => intro i; exact eq
  | cons x xs ih =>
    intro i
    rw [erase,erase]
    split
    · exact repairEq xs _ _ _ _ eq
    · exact ih _

theorem verified (e : Boundary c p s) :
    ∃ t, Run c s t ∧ Final c p s t 0 (result c p s) ∧ Footprint c p s t := by
  obtain ⟨v,seg,branch⟩ := start e
  by_cases emp : c.q.used = 0
  · rw [if_pos emp] at branch
    refine ⟨v,by rw [Run,if_pos emp]; exact seg,?_,?_⟩
    · rw [result,reference,if_pos emp]; exact branch
    · intro a _
      rw [branch.2.2.2]
  rw [if_neg emp] at branch
  have entry := enter e emp branch
  obtain ⟨t,run,st,pc,status,mem⟩ := IdxDel.RISCV64.verified entry
  refine ⟨t,by rw [Run,if_neg emp]; exact ⟨v,seg,run⟩,
    ⟨branch.1.trans st,pc,status,?_⟩,?_⟩
  · rw [mem,result,reference,if_neg emp]
    exact eraseEq p c.q.del _ branch.2.2.2.2.2
  · intro a ha
    rw [mem]
    exact (IdxDel.RISCV64.footprint entry a (fun x hx => ha _ (.inr hx))).trans
      (away e branch a (fun x hx => ha _ (.inl hx)))

end Libp2p.SeenDropTail.RISCV64
