import Proofs.StreamOpenRISCV64Literal
import Proofs.StreamOpenRISCV64Pack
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


theorem stepSuccessor (e : Boundary c p s) (loc0 : Delta p c.localMem.Contains m t) (l92 : Live c p s t 92) (mem : t.mem = (staged3 c p m).mem)
    (k2 : t.regs.get? .x2 = some (c.frame))
    (k10 : t.regs.get? .x10 = some (c.state))
    (k15 : t.regs.get? .x15 = some (loadWord p m (c.state+slot c.q+112))) :
    ∃ u, Segment c.base c.caller t (successorPath c) u ∧ Live c p s u 97 ∧
      u.mem = (staged3 c p m).mem ∧ u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x10 = some (c.state) ∧ u.regs.get? .x17 = some (loadWord p m (c.state+1312) + loadWord p m (c.state+slot c.q+112) * 368 + 120) := by
  let m92 := t
  have ptr92 : m92.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m92,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k15,BitVec.add_zero] <;> rfl
  have ok92 : c.readable (c.state+1312) 8 := ⟨rfl,.inl (baseWrite e)⟩
  have read92 : loadWord p m92 (c.state+1312) = loadWord p m (c.state+1312) := by
    have here : ∀ x, AtByte (c.state+1312) 8 x → c.stateMem.Contains x := by
      intro x h
      exact statePart e (i:=1312) (by have := stateFit e.valid; omega) h
    have loc : Delta p c.localMem.Contains m m92 := loc0.same rfl
    exact Delta.read e loc (fun _ h => .inl h) (fun _ g => .inr (.inl (here _ g)))
      (fun _ g => e.disjoint _ (here _ g))
  let m93 := advanceRegister c.base 92 m92 .x17 (loadWord p m (c.state+1312))
  obtain ⟨h92,l93⟩ := l92.load (j:=93) (ptr:=c.state) (a:=c.state+1312) (word:=loadWord p m (c.state+1312)) e
    (.Regidx 10) (.Regidx 17) 1312 .x17 id rfl ok92 (alignRead e ok92) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr92))
    read92 put17 rfl (by decide) rfl
  have r92 : Recorded c (event c.base 92 (some (c.state+1312,8))) m92 m93 := by
    apply h92.recorded
    change event c.base 92 ((m92.regs.get? .x10).map (fun y => (y + (1312#64),8))) = _
    rw [ptr92]; rfl
  have ex93 := Observed.RISCV64.execute_addi (prepared c.base 93 m93) _ (.Regidx 0) (.Regidx 16) 368 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 93 m93) = .ok 0#64 _ from rfl) (put16 _ _)
  let m94 := advanceRegister c.base 93 m93 .x16 (368#64)
  obtain ⟨h93,l94⟩ := l93.writeReg (j:=94) e .x16 (368#64) rfl (by decide) rfl ex93
  have r93 : Recorded c (event c.base 93) m93 m94 := h93.recorded rfl
  have lhs94 : m94.regs.get? .x15 = some (loadWord p m (c.state+slot c.q+112)) := by
    simp (disch := decide) only [m94,m93,m92,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k15,BitVec.add_zero] <;> rfl
  have rhs94 : m94.regs.get? .x16 = some (368#64) := by
    simp (disch := decide) only [m94,m93,m92,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k15,BitVec.add_zero] <;> rfl
  have ex94 := ShellSize.RISCV64.execute_multiply (prepared c.base 94 m94) (.Regidx 15) (.Regidx 16) (.Regidx 15) _ _ _
    (reg15 _ _ ((prepare_read (by decide)).trans lhs94)) (reg16 _ _ ((prepare_read (by decide)).trans rhs94)) (put15 _ _)
  let m95 := advanceRegister c.base 94 m94 .x15 (loadWord p m (c.state+slot c.q+112) * 368#64)
  obtain ⟨h94,l95⟩ := l94.writeReg (j:=95) e .x15 (loadWord p m (c.state+slot c.q+112) * 368#64) rfl (by decide) rfl ex94
  have r94 : Recorded c (event c.base 94) m94 m95 := h94.recorded rfl
  have lhs95 : m95.regs.get? .x17 = some (loadWord p m (c.state+1312)) := by
    simp (disch := decide) only [m95,m94,m93,m92,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k15,BitVec.add_zero] <;> rfl
  have rhs95 : m95.regs.get? .x15 = some (loadWord p m (c.state+slot c.q+112) * 368) := by
    simp (disch := decide) only [m95,m94,m93,m92,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k15,BitVec.add_zero] <;> rfl
  have ex95 := Observed.RISCV64.execute_add (prepared c.base 95 m95) _ (.Regidx 15) (.Regidx 17) (.Regidx 17) _ _
    (reg17 _ _ ((prepare_read (by decide)).trans lhs95)) (reg15 _ _ ((prepare_read (by decide)).trans rhs95)) (put17 _ _)
  let m96 := advanceRegister c.base 95 m95 .x17 (loadWord p m (c.state+1312) + loadWord p m (c.state+slot c.q+112) * 368)
  obtain ⟨h95,l96⟩ := l95.writeReg (j:=96) e .x17 (loadWord p m (c.state+1312) + loadWord p m (c.state+slot c.q+112) * 368) rfl (by decide) rfl ex95
  have r95 : Recorded c (event c.base 95) m95 m96 := h95.recorded rfl
  have src96 : m96.regs.get? .x17 = some (loadWord p m (c.state+1312) + loadWord p m (c.state+slot c.q+112) * 368) := by
    simp (disch := decide) only [m96,m95,m94,m93,m92,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k15,BitVec.add_zero] <;> rfl
  have ex96 := Observed.RISCV64.execute_addi (prepared c.base 96 m96) _ (.Regidx 17) (.Regidx 17) 120 _
    (reg17 _ _ ((prepare_read (by decide)).trans src96)) (put17 _ _)
  let m97 := advanceRegister c.base 96 m96 .x17 (loadWord p m (c.state+1312) + loadWord p m (c.state+slot c.q+112) * 368+120)
  obtain ⟨h96,l97⟩ := l96.writeReg (j:=97) e .x17 (loadWord p m (c.state+1312) + loadWord p m (c.state+slot c.q+112) * 368+120) rfl (by decide) rfl ex96
  have r96 : Recorded c (event c.base 96) m96 m97 := h96.recorded rfl
  refine ⟨m97,r92 (r93 (r94 (r95 (r96 (.done _))))),l97,mem,?_,?_,?_⟩
  · simp (disch := decide) only [m97,m96,m95,m94,m93,m92,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k15,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m97,m96,m95,m94,m93,m92,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k15,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m97,m96,m95,m94,m93,m92,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k15,BitVec.add_zero] <;> rfl

end Libp2p.StreamOpen.RISCV64
