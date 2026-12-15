import Proofs.ConnProposeMuxerRISCV64Ready
import Proofs.BehaviourPenaltyRISCV64Retire
noncomputable section
namespace Libp2p.ConnProposeMuxer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem shortBuffer (e : Boundary c p s) (hf : ¬fits c.q) :
    ∃ u, Segment c.base c.caller s [event c.base 0 (some (c.state+152,8)), event c.base 1, event c.base 2] u ∧
      Live c p s u 26 ∧ u.mem = s.mem := by
  let t0 := s
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,by simpa [sitePC,siteAt,sites] using e.pc⟩
  obtain ⟨used,flags,mux,_⟩ := e.inputs
  have lim := e.valid.capacity
  have cap : (734#64).toNat < (word c.q.used).toNat ↔ ¬fits c.q := by
    simp [fits,word,Nat.mod_eq_of_lt (show c.q.used < 2^64 by omega)]
  let t1 := advanceRegister c.base 0 t0 .x15 (word c.q.used)
  obtain ⟨h0,l1⟩ := l0.load (j:=1) (ptr:=c.state) (a:=c.state+152) (word:=word c.q.used) e
    (.Regidx 10) (.Regidx 15) 152 .x15 id rfl (.inl ⟨rfl,.inl (.inr rfl)⟩) (aligned_offset _ 152 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans e.statePtr)) used put15 rfl (by decide) rfl
  have edge0 : Recorded c (event c.base 0 (some (c.state+152,8))) t0 t1 := by
    apply h0.recorded
    change event c.base 0 ((t0.regs.get? .x10).map (fun x => (x + 152#64,8))) = _
    rw [e.statePtr]; rfl
  let m1 := prepared c.base 1 t1
  have ex1 := Observed.RISCV64.execute_addi m1 _ (.Regidx 0) (.Regidx 13) 734 0 rfl (put13 m1 _)
  let t2 := advanceRegister c.base 1 t1 .x13 (734#64)
  obtain ⟨h1,l2⟩ := l1.writeReg (j:=2) e .x13 (734#64) rfl (by decide) rfl ex1
  have edge1 : Recorded c (event c.base 1) t1 t2 := h1.recorded rfl
  have r15at2 : t2.regs.get? .x15 = some (word c.q.used) := by
    simp (disch := decide) only [t2,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have ex2 := branch2 e l2 (advance_known _ _ _ _ _ (by decide)) r15at2
  dsimp only at ex2
  erw [if_pos (cap.mpr hf)] at ex2
  let t3 := redirect c.base 2 26 t2
  obtain ⟨h2,l3⟩ := l2.taken (j:=26) e ex2
  have edge2 : Recorded c (event c.base 2) t2 t3 := h2.recorded rfl
  refine ⟨t3,?_,l3,rfl⟩
  exact edge0 (edge1 (edge2 (.done _)))

end Libp2p.ConnProposeMuxer.RISCV64
