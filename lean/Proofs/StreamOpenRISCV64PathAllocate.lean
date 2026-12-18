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


theorem stepAllocate (e : Boundary c p s)  (l19 : Live c p s t 19) (mem : t.mem = (reserved c p s).mem)
    (k2 : t.regs.get? .x2 = some (c.frame))
    (k10 : t.regs.get? .x10 = some (c.state))
    (k15 : t.regs.get? .x15 = some (wire c.q)) :
    ∃ u, Segment c.base c.caller t (allocatePath c) u ∧ Stable p s u ∧ allocArgs c p s u := by
  let m19 := t
  have ptr19 : m19.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m19,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k15,BitVec.add_zero] <;> rfl
  have val19 : m19.regs.get? .x15 = some (wire c.q) := by
    simp (disch := decide) only [m19,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k15,BitVec.add_zero] <;> rfl
  let m20 := storeAdvanced p c.base 19 m19 (c.frame+56) (wire c.q)
  have ok19 : c.writable (c.frame+56) := (.inl ⟨56,by decide,by decide,rfl⟩ : c.writable (c.frame+56))
  obtain ⟨h19,l20⟩ := l19.store (j:=20) (word:=wire c.q) (ptr:=c.frame) (a:=c.frame+56) e
    (.Regidx 15) (.Regidx 2) 56 rfl ok19 (alignWrite e ok19) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr19))
    (reg15 _ _ ((prepare_read (by decide)).trans val19)) rfl
  have r19 : Recorded c (event c.base 19 (some (c.frame+56,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x2).map (fun y => (y + (56#64),8))) = _
    rw [ptr19]; rfl
  have ex20 := Observed.RISCV64.execute_addi (prepared c.base 20 m20) _ (.Regidx 0) (.Regidx 14) 1 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 20 m20) = .ok 0#64 _ from rfl) (put14 _ _)
  let m21 := advanceRegister c.base 20 m20 .x14 (1#64)
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x14 (1#64) rfl (by decide) rfl ex20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
  have ptr21 : m21.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m21,m20,m19,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k15,BitVec.add_zero] <;> rfl
  have val21 : m21.regs.get? .x14 = some (1#64) := by
    simp (disch := decide) only [m21,m20,m19,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k15,BitVec.add_zero] <;> rfl
  let m22 := storeAdvanced p c.base 21 m21 (c.frame+64) (1#64)
  have ok21 : c.writable (c.frame+64) := (.inl ⟨64,by decide,by decide,rfl⟩ : c.writable (c.frame+64))
  obtain ⟨h21,l22⟩ := l21.store (j:=22) (word:=1#64) (ptr:=c.frame) (a:=c.frame+64) e
    (.Regidx 14) (.Regidx 2) 64 rfl ok21 (alignWrite e ok21) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr21))
    (reg14 _ _ ((prepare_read (by decide)).trans val21)) rfl
  have r21 : Recorded c (event c.base 21 (some (c.frame+64,8))) m21 m22 := by
    apply h21.recorded
    change event c.base 21 ((m21.regs.get? .x2).map (fun y => (y + (64#64),8))) = _
    rw [ptr21]; rfl
  have src22 : m22.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m22,m21,m20,m19,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k15,BitVec.add_zero] <;> rfl
  have ex22 := Observed.RISCV64.execute_addi (prepared c.base 22 m22) _ (.Regidx 2) (.Regidx 11) 48 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src22)) (put11 _ _)
  let m23 := advanceRegister c.base 22 m22 .x11 (c.frame+48)
  obtain ⟨h22,l23⟩ := l22.writeReg (j:=23) e .x11 (c.frame+48) rfl (by decide) rfl ex22
  have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl
  have src23 : m23.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m23,m22,m21,m20,m19,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k15,BitVec.add_zero] <;> rfl
  have ex23 := Observed.RISCV64.execute_addi (prepared c.base 23 m23) _ (.Regidx 2) (.Regidx 12) 72 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src23)) (put12 _ _)
  let m24 := advanceRegister c.base 23 m23 .x12 (c.frame+72)
  obtain ⟨h23,l24⟩ := l23.writeReg (j:=24) e .x12 (c.frame+72) rfl (by decide) rfl ex23
  have r23 : Recorded c (event c.base 23) m23 m24 := h23.recorded rfl
  let m25 := enterAlloc c.base m24
  obtain ⟨h24,stable⟩ := transferAlloc e l24
  have r24 : Recorded c (event c.base 24) m24 m25 := h24.recorded rfl
  refine ⟨m25,r19 (r20 (r21 (r22 (r23 (r24 (.done _)))))),stable,⟨?_,?_,?_,?_,?_⟩,?_,(storeEq (storeEq mem (c.frame+56) (wire c.q) p) (c.frame+64) (1#64) p)⟩
  · exact read_put _ _ _
  · unfold m25 enterAlloc
    rw [read_put_other _ _ _ _ (by decide),read_put,linkAlloc]
  · simp (disch := decide) only [m25,m24,m23,m22,m21,m20,m19,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k15,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m25,m24,m23,m22,m21,m20,m19,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k15,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m25,m24,m23,m22,m21,m20,m19,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k15,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m25,m24,m23,m22,m21,m20,m19,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,k15,BitVec.add_zero] <;> rfl

end Libp2p.StreamOpen.RISCV64
