import Proofs.StreamOpenRISCV64Literal
import Proofs.StreamOpenRISCV64Initial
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


theorem stepMux (e : Boundary c p s) (nq : ¬quic c.q) (l12 : Live c p s t 12) (mem : t.mem = (initial c p s).mem)
    (k2 : t.regs.get? .x2 = some (c.frame))
    (k10 : t.regs.get? .x10 = some (c.state))
    (k13 : t.regs.get? .x13 = some (c.state+conn c.q))
    (k14 : t.regs.get? .x14 = some (c.q.flags)) :
    ∃ u, Segment c.base c.caller t (muxPath c) u ∧ Live c p s u (if c.q.flags &&& 2 = 0 then 17 else 16) ∧
      u.mem = (initial c p s).mem ∧ u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x10 = some (c.state) ∧ u.regs.get? .x13 = some (c.state+conn c.q) ∧ u.regs.get? .x15 = some (c.q.nextId) ∧ u.regs.get? .x16 = some (1#64) := by
  let m12 := t
  have ptr12 : m12.regs.get? .x13 = some (c.state+conn c.q) := by
    simp (disch := decide) only [m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> rfl
  have ok12 : c.readable (c.state+conn c.q+1488) 8 := ⟨rfl,.inl (connWrite e 1488 (by decide) (by decide))⟩
  have read12 : loadWord p m12 (c.state+conn c.q+1488) = c.q.nextId := by
    have h : Delta p c.localMem.Contains s m12 := (initLocal e).same mem
    exact (Delta.read e h (fun _ h => .inl h) (a:=c.state+conn c.q+1488)
      (fun _ a => .inr (.inl (connPart e 1488 (by decide) a)))
      (fun _ a g => e.disjoint _ (connPart e 1488 (by decide) a) g)).trans (e.inputs.id nq)
  let m13 := advanceRegister c.base 12 m12 .x15 (c.q.nextId)
  obtain ⟨h12,l13⟩ := l12.load (j:=13) (ptr:=c.state+conn c.q) (a:=c.state+conn c.q+1488) (word:=c.q.nextId) e
    (.Regidx 13) (.Regidx 15) 1488 .x15 id rfl ok12 (alignRead e ok12) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr12))
    read12 put15 rfl (by decide) rfl
  have r12 : Recorded c (event c.base 12 (some (c.state+conn c.q+1488,8))) m12 m13 := by
    apply h12.recorded
    change event c.base 12 ((m12.regs.get? .x13).map (fun y => (y + (1488#64),8))) = _
    rw [ptr12]; rfl
  have ex13 := Observed.RISCV64.execute_addi (prepared c.base 13 m13) _ (.Regidx 0) (.Regidx 16) 1 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 13 m13) = .ok 0#64 _ from rfl) (put16 _ _)
  let m14 := advanceRegister c.base 13 m13 .x16 (1#64)
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x16 (1#64) rfl (by decide) rfl ex13
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  have src14 : m14.regs.get? .x14 = some (c.q.flags) := by
    simp (disch := decide) only [m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> rfl
  have ex14 := ShellSize.RISCV64.execute_andi (prepared c.base 14 m14) _ (.Regidx 14) (.Regidx 17) 2 _
    (reg14 _ _ ((prepare_read (by decide)).trans src14)) (put17 _ _)
  let m15 := advanceRegister c.base 14 m14 .x17 (c.q.flags &&& 2)
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x17 (c.q.flags &&& 2) rfl (by decide) rfl ex14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  have bl : m15.regs.get? .x17 = some (c.q.flags &&& 2) := by
    simp (disch := decide) only [m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> rfl
  let m16 := go c.base 15 17 m15 (c.q.flags &&& 2 = 0#64)
  obtain ⟨h15,l16⟩ := l15.choose (j:=17) (k:=16) e rfl (c.q.flags &&& 2 = 0#64) (branch15 e l15 bl)
  have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
  refine ⟨m16,r12 (r13 (r14 (r15 (.done _)))),l16,(go_mem _ _ _ _ _).trans mem,?_,?_,?_,?_,?_⟩
  · simp (disch := decide) only [m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k13,k14,BitVec.add_zero] <;> rfl

end Libp2p.StreamOpen.RISCV64
