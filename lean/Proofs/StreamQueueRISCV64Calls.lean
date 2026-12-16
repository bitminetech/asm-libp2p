import Proofs.StreamQueueRISCV64Frame
import Proofs.StreamQueueInputs
noncomputable section
namespace Libp2p.StreamQueue.RISCV64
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

def jumped (base : Word) (i : Fin 41) (t : Machine) (link target : Word) :=
  put (put (put (prepared base i t) .nextPC target) .x1 link) .PC target
theorem jumped_read (base : Word) (i : Fin 41) (t : Machine) (link target : Word) (r : Register)
    (h1 : r ≠ .x1) (h2 : r ≠ .PC) (h3 : r ≠ .nextPC) :
    (jumped base i t link target).regs.get? r = t.regs.get? r := by
  rw [jumped,read_put_other _ _ _ _ h2,read_put_other _ _ _ _ h1,read_put_other _ _ _ _ h3,prepare_read h3]

theorem Live.call {i : Fin 41} (l : Live c p s t i) (e : Boundary c p s)
    (d : BitVec 21) (link target : Word) (shape : (siteAt i).scalar = .JAL (d,.Regidx 1))
    (next : sequentialTarget c.base i = link) (dest : sitePC c.base i + d.signExtend 64 = target)
    (even : target.toNat % 2 = 0) :
    let m := jumped c.base i t link target
    Edge c i t m ∧ Stable p s m ∧ m.regs.get? .PC = some target ∧ m.regs.get? .x1 = some link := by
  have prep : Stable p s (prepared c.base i t) := l.stable.put .nextPC _ rfl
  have ex := execute_call (prepared c.base i t) (sitePC c.base i) link d
    ((prepare_read (by decide)).trans l.pc) ((read_put _ _ _).trans (congrArg some next))
    (by rw [dest]; simpa using VarintLength.RISCV64.aligned_offset _ even 0 (by decide))
    (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e (by rw [shape]; exact ex) ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl,
    read_put _ _ _,(read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)⟩
  exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

def ToAlloc (c : Call) (p : Mapping) (s t : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some c.alloc.base ∧ t.regs.get? .x1 = some c.alloc.caller ∧
  t.regs.get? .x2 = some c.frame ∧ t.regs.get? .x10 = some c.state ∧
  t.regs.get? .x11 = some c.key ∧ t.mem = (spill c p (saved c p s)).mem
def Resume (c : Call) (p : Mapping) (s t : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some (c.base+152) ∧ t.regs.get? .x2 = some c.frame ∧
  t.regs.get? .x10 = some (status c.q) ∧ t.mem = (result c p s).mem ∧ Frame p c.owned s t ∧
  loadWord p t (c.frame+24) = c.caller

theorem allocBridge (h : Stable p s t) (lr : t.regs.get? .x1 = some c.alloc.caller)
    (sp : t.regs.get? .x2 = some c.frame) : GSAlloc.RISCV64.Stable p (allocState c s) t := by
  have pre : Stable p s (allocState c s) :=
    (((Stable.refl p s).put .x1 c.alloc.caller rfl).put .x2 c.frame rfl).put .PC _ rfl
  refine ⟨?_,h.tags,h.effects,h.cycles,h.choices,h.ordinary⟩
  intro r keep
  by_cases x : r = .x1
  · subst r; simp (disch := decide) only [allocState,read_put_other,read_put,lr]
  by_cases y : r = .x2
  · subst r; simp (disch := decide) only [allocState,read_put_other,read_put,sp]
  have k : volatile r = false := by cases r <;> first | exact keep | contradiction
  exact (h.registers r k).trans (pre.registers r k).symm

theorem allocStable (h : GSAlloc.RISCV64.Stable p s t) : Stable p s t := by
  refine ⟨?_,h.tags,h.effects,h.cycles,h.choices,h.ordinary⟩
  intro r keep
  exact h.registers r (by cases r <;> first | exact keep | contradiction)


end Libp2p.StreamQueue.RISCV64
