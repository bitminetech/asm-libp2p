import Proofs.OnConnectedRISCV64Ready
import Proofs.OnConnectedGeometry
import Proofs.BehaviourPenaltyRISCV64Retire
noncomputable section
namespace Libp2p.OnConnected.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem outside (e : Boundary c p s) (hi : ¬inTable c.q) :
    ∃ u, Segment c.base c.caller s [event c.base 0 (some (c.input+16,8)), event c.base 1, event c.base 2, event c.base 3 (some (c.state+1304,8)), event c.base 4] u ∧
      Live c p s u 43 ∧ u.mem = s.mem := by
  let t0 := s
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,by simpa [sitePC,siteAt,sites] using e.pc⟩
  obtain ⟨handle,count,start,fields,_⟩ := e.inputs
  let t1 := advanceRegister c.base 0 t0 .x14 (c.q.handle)
  obtain ⟨h0,l1⟩ := l0.load (j:=1) (ptr:=c.input) (a:=c.input+16) (word:=c.q.handle) e
    (.Regidx 12) (.Regidx 14) 16 .x14 id rfl (.inl ⟨rfl,.inl rfl⟩) (aligned_offset _ 16 e.inputAligned (by decide)) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans e.inputPtr)) handle put14 rfl (by decide) rfl
  have edge0 : Recorded c (event c.base 0 (some (c.input+16,8))) t0 t1 := by
    apply h0.recorded
    change event c.base 0 ((t0.regs.get? .x12).map (fun x => (x + 16#64,8))) = _
    rw [e.inputPtr]; rfl
  let m1 := prepared c.base 1 t1
  have lhs1 := (reg14 m1 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  have ex1 := Slot.RISCV64.execute_slli m1 _ (.Regidx 14) (.Regidx 15) _ lhs1 (put15 m1 _)
  let t2 := advanceRegister c.base 1 t1 .x15 (c.q.handle <<< 32)
  obtain ⟨h1,l2⟩ := l1.writeReg (j:=2) e .x15 (c.q.handle <<< 32) rfl (by decide) rfl ex1
  have edge1 : Recorded c (event c.base 1) t1 t2 := h1.recorded rfl
  let m2 := prepared c.base 2 t2
  have lhs2 := (reg15 m2 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  have ex2 := Slot.RISCV64.execute_srli m2 _ (.Regidx 15) (.Regidx 15) _ lhs2 (put15 m2 _)
  simp only [Slot.RISCV64.high_shift_low] at ex2
  let t3 := advanceRegister c.base 2 t2 .x15 (index c.q)
  obtain ⟨h2,l3⟩ := l2.writeReg (j:=3) e .x15 (index c.q) rfl (by decide) rfl ex2
  have edge2 : Recorded c (event c.base 2) t2 t3 := h2.recorded rfl
  have r10at3 : t3.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact e.statePtr
  let t4 := advanceRegister c.base 3 t3 .x16 (word c.q.geom.count)
  obtain ⟨h3,l4⟩ := l3.load (j:=4) (ptr:=c.state) (a:=c.state+1304) (word:=word c.q.geom.count) e
    (.Regidx 10) (.Regidx 16) 1304 .x16 id rfl (.inl ⟨rfl,.inr (.inl rfl)⟩) (aligned_offset _ 1304 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r10at3)) count put16 rfl (by decide) rfl
  have edge3 : Recorded c (event c.base 3 (some (c.state+1304,8))) t3 t4 := by
    apply h3.recorded
    change event c.base 3 ((t3.regs.get? .x10).map (fun x => (x + 1304#64,8))) = _
    rw [r10at3]; rfl
  have r15at4 : t4.regs.get? .x15 = some (index c.q) := by
    simp (disch := decide) only [t4,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have ex4 := branch4 e l4 r15at4 (advance_known _ _ _ _ _ (by decide))
  dsimp only at ex4
  erw [if_neg hi] at ex4
  let t5 := redirect c.base 4 43 t4
  obtain ⟨h4,l5⟩ := l4.taken (j:=43) e ex4
  have edge4 : Recorded c (event c.base 4) t4 t5 := h4.recorded rfl
  refine ⟨t5,?_,l5,rfl⟩
  exact edge0 (edge1 (edge2 (edge3 (edge4 (.done _)))))

end Libp2p.OnConnected.RISCV64
