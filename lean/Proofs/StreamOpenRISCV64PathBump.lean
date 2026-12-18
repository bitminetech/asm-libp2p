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


theorem stepBump (e : Boundary c p s)  (l17 : Live c p s t 17) (mem : t.mem = (initial c p s).mem)
    (k2 : t.regs.get? .x2 = some (c.frame))
    (k10 : t.regs.get? .x10 = some (c.state))
    (k13 : t.regs.get? .x13 = some (c.state+conn c.q))
    (k15 : t.regs.get? .x15 = some (c.q.nextId))
    (k16 : t.regs.get? .x16 = some (if yamux c.q then 2 else 1)) :
    ∃ u, Segment c.base c.caller t (bumpPath c) u ∧ Live c p s u 19 ∧
      u.mem = (storeWord p (initial c p s) (c.state+conn c.q+1488) (following c.q)).mem ∧ u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x10 = some (c.state) ∧ u.regs.get? .x15 = some (c.q.nextId) := by
  let m17 := t
  have lhs17 : m17.regs.get? .x16 = some (if yamux c.q then 2 else 1) := by
    simp (disch := decide) only [m17,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k15,k16,BitVec.add_zero] <;> rfl
  have rhs17 : m17.regs.get? .x15 = some (c.q.nextId) := by
    simp (disch := decide) only [m17,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k15,k16,BitVec.add_zero] <;> rfl
  have ex17 := Observed.RISCV64.execute_add (prepared c.base 17 m17) _ (.Regidx 15) (.Regidx 16) (.Regidx 16) _ _
    (reg16 _ _ ((prepare_read (by decide)).trans lhs17)) (reg15 _ _ ((prepare_read (by decide)).trans rhs17)) (put16 _ _)
  rw [show (if yamux c.q then 2 else 1) + (c.q.nextId) = following c.q from BitVec.add_comm _ _] at ex17
  let m18 := advanceRegister c.base 17 m17 .x16 (following c.q)
  obtain ⟨h17,l18⟩ := l17.writeReg (j:=18) e .x16 (following c.q) rfl (by decide) rfl ex17
  have r17 : Recorded c (event c.base 17) m17 m18 := h17.recorded rfl
  have ptr18 : m18.regs.get? .x13 = some (c.state+conn c.q) := by
    simp (disch := decide) only [m18,m17,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k15,k16,BitVec.add_zero] <;> rfl
  have val18 : m18.regs.get? .x16 = some (following c.q) := by
    simp (disch := decide) only [m18,m17,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k15,k16,BitVec.add_zero] <;> rfl
  let m19 := storeAdvanced p c.base 18 m18 (c.state+conn c.q+1488) (following c.q)
  have ok18 : c.writable (c.state+conn c.q+1488) := (connWrite e 1488 (by decide) (by decide))
  obtain ⟨h18,l19⟩ := l18.store (j:=19) (word:=following c.q) (ptr:=c.state+conn c.q) (a:=c.state+conn c.q+1488) e
    (.Regidx 16) (.Regidx 13) 1488 rfl ok18 (alignWrite e ok18) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr18))
    (reg16 _ _ ((prepare_read (by decide)).trans val18)) rfl
  have r18 : Recorded c (event c.base 18 (some (c.state+conn c.q+1488,8))) m18 m19 := by
    apply h18.recorded
    change event c.base 18 ((m18.regs.get? .x13).map (fun y => (y + (1488#64),8))) = _
    rw [ptr18]; rfl
  refine ⟨m19,r17 (r18 (.done _)),l19,(storeEq mem (c.state+conn c.q+1488) (following c.q) p),?_,?_,?_⟩
  · simp (disch := decide) only [m19,m18,m17,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k15,k16,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m19,m18,m17,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k15,k16,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m19,m18,m17,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k15,k16,BitVec.add_zero] <;> rfl

end Libp2p.StreamOpen.RISCV64
