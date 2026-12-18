import Proofs.StreamOpenRISCV64Literal
import Proofs.StreamOpenRISCV64Ranges
noncomputable section
namespace Libp2p.StreamOpen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open SeenFind (AtByte)

variable {m n : Machine}


theorem stepYamux (e : Boundary c p s)  (l16 : Live c p s t 16) (mem : t.mem = m.mem)
    (k2 : t.regs.get? .x2 = some (c.frame))
    (k10 : t.regs.get? .x10 = some (c.state))
    (k13 : t.regs.get? .x13 = some (c.state+conn c.q))
    (k15 : t.regs.get? .x15 = some (c.q.nextId)) :
    ∃ u, Segment c.base c.caller t (yamuxPath c) u ∧ Live c p s u 17 ∧
      u.mem = m.mem ∧ u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x10 = some (c.state) ∧ u.regs.get? .x13 = some (c.state+conn c.q) ∧ u.regs.get? .x15 = some (c.q.nextId) ∧ u.regs.get? .x16 = some (2#64) := by
  let m16 := t
  have ex16 := Observed.RISCV64.execute_addi (prepared c.base 16 m16) _ (.Regidx 0) (.Regidx 16) 2 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 16 m16) = .ok 0#64 _ from rfl) (put16 _ _)
  let m17 := advanceRegister c.base 16 m16 .x16 (2#64)
  obtain ⟨h16,l17⟩ := l16.writeReg (j:=17) e .x16 (2#64) rfl (by decide) rfl ex16
  have r16 : Recorded c (event c.base 16) m16 m17 := h16.recorded rfl
  refine ⟨m17,r16 (.done _),l17,mem,?_,?_,?_,?_,?_⟩
  · simp (disch := decide) only [m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k15,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k15,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k15,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k15,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k15,BitVec.add_zero] <;> rfl

end Libp2p.StreamOpen.RISCV64
