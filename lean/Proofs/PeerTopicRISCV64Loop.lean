import Proofs.PeerTopicRISCV64Byte
noncomputable section
namespace Libp2p.PeerTopic.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem one (e : Boundary c p s) (hf : fits c.q) (i : Nat) (hi : i < c.q.n)
    (d : Inv c p s t i) :
    ∃ u, Segment c.base c.caller t [event c.base 25, event c.base 26, event c.base 27 (some (c.topic+32+word i,1)), event c.base 28, event c.base 29 (some (c.dst+40+word i,1)), event c.base 30, event c.base 31] u ∧
      Inv c p s u (i+1) ∧ u.mem = (storeByte p t (c.dst+40+word i) (c.q.payload i)).mem := by
  let t25 := t
  have l25 := d.live
  have neq : word i ≠ word c.q.n := by
    have bound := e.valid.name
    intro eq
    have a := congrArg BitVec.toNat eq
    simp [word, Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt (show c.q.n < 2^64 by omega)] at a
    omega
  have ex25 := branch25 e l25 d.idx d.len
  dsimp only at ex25
  erw [if_neg neq] at ex25
  let t26 := proceed c.base 25 t25
  obtain ⟨h25,l26⟩ := l25.fall (j:=26) e rfl ex25
  have edge25 : Recorded c (event c.base 25) t25 t26 := h25.recorded rfl
  let m26 := prepared c.base 26 t26
  have r11at26 : t26.regs.get? .x11 = some (c.topic+32) := by
    simp (disch := decide) only [t26,advance_other,proceeded,redirected,store_other,stored_other]
    exact d.src
  have r12at26 : t26.regs.get? .x12 = some (word i) := by
    simp (disch := decide) only [t26,advance_other,proceeded,redirected,store_other,stored_other]
    exact d.idx
  have ex26 := Observed.RISCV64.execute_add m26 _ (.Regidx 12) (.Regidx 11) (.Regidx 17) _ _ (reg11 m26 _ ((prepare_read (by decide)).trans r11at26)) (reg12 m26 _ ((prepare_read (by decide)).trans r12at26)) (put17 m26 _)
  let t27 := advanceRegister c.base 26 t26 .x17 (c.topic+32+word i)
  obtain ⟨h26,l27⟩ := l26.writeReg (j:=27) e .x17 (c.topic+32+word i) rfl (by decide) rfl ex26
  have edge26 : Recorded c (event c.base 26) t26 t27 := h26.recorded rfl
  have r17at27 : t27.regs.get? .x17 = some (c.topic+32+word i) := by
    exact (advance_known _ _ _ _ _ (by decide))
  let t28 := advanceRegister c.base 27 t27 .x17 ((c.q.payload i).setWidth 64)
  obtain ⟨h27,l28⟩ := loadName e l27 i hi r17at27 d.frozen
  have edge27 : Recorded c (event c.base 27 (some (c.topic+32+word i,1))) t27 t28 := by
    apply h27.recorded
    change event c.base 27 ((t27.regs.get? .x17).map (fun x => (x + (0#64),1))) = _
    rw [r17at27];simp only [Option.map_some,BitVec.add_zero]
  let m28 := prepared c.base 28 t28
  have r15at28 : t28.regs.get? .x15 = some (c.dst+40) := by
    simp (disch := decide) only [t28,t27,t26,advance_other,proceeded,redirected,store_other,stored_other]
    exact d.dst
  have r12at28 : t28.regs.get? .x12 = some (word i) := by
    simp (disch := decide) only [t28,t27,advance_other,proceeded,redirected,store_other,stored_other]
    exact r12at26
  have ex28 := Observed.RISCV64.execute_add m28 _ (.Regidx 12) (.Regidx 15) (.Regidx 16) _ _ (reg15 m28 _ ((prepare_read (by decide)).trans r15at28)) (reg12 m28 _ ((prepare_read (by decide)).trans r12at28)) (put16 m28 _)
  let t29 := advanceRegister c.base 28 t28 .x16 (c.dst+40+word i)
  obtain ⟨h28,l29⟩ := l28.writeReg (j:=29) e .x16 (c.dst+40+word i) rfl (by decide) rfl ex28
  have edge28 : Recorded c (event c.base 28) t28 t29 := h28.recorded rfl
  have r16at29 : t29.regs.get? .x16 = some (c.dst+40+word i) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have r17at29 : t29.regs.get? .x17 = some ((c.q.payload i).setWidth 64) := by
    simp (disch := decide) only [t29,advance_other,proceeded,redirected,store_other,stored_other]
    exact (advance_known _ _ _ _ _ (by decide))
  let t30 := stored p c.base (c.dst+40+word i) (c.q.payload i) t29
  obtain ⟨h29,l30,frozen⟩ := storeName e l29 (a:=c.dst+40+word i) (v:=c.q.payload i)
    ⟨hf,i,hi,rfl⟩ r16at29 r17at29
  have edge29 : Recorded c (event c.base 29 (some (c.dst+40+word i,1))) t29 t30 := by
    apply h29.recorded
    change event c.base 29 ((t29.regs.get? .x16).map (fun x => (x + (0#64),1))) = _
    rw [r16at29];simp only [Option.map_some,BitVec.add_zero]
  let m30 := prepared c.base 30 t30
  have r12at30 : t30.regs.get? .x12 = some (word i) := by
    simp (disch := decide) only [t30,t29,advance_other,proceeded,redirected,store_other,stored_other]
    exact r12at28
  have ex30 := Observed.RISCV64.execute_addi m30 _ (.Regidx 12) (.Regidx 12) (1) _ (reg12 m30 _ ((prepare_read (by decide)).trans r12at30)) (put12 m30 _)
  erw [← BitVec.ofNat_add] at ex30
  let t31 := advanceRegister c.base 30 t30 .x12 (word (i+1))
  obtain ⟨h30,l31⟩ := l30.writeReg (j:=31) e .x12 (word (i+1)) rfl (by decide) rfl ex30
  have edge30 : Recorded c (event c.base 30) t30 t31 := h30.recorded rfl
  let t32 := redirect c.base 31 25 t31
  obtain ⟨h31,l32⟩ := l31.taken (j:=25) e (jump31 e l31)
  have edge31 : Recorded c (event c.base 31) t31 t32 := h31.recorded rfl
  have r11at32 : t32.regs.get? .x11 = some (c.topic+32) := by
    simp (disch := decide) only [t32,t31,t30,t29,t28,t27,advance_other,proceeded,redirected,store_other,stored_other]
    exact r11at26
  have r12at32 : t32.regs.get? .x12 = some (word (i+1)) := by
    simp (disch := decide) only [t32,advance_other,proceeded,redirected,store_other,stored_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r13at32 : t32.regs.get? .x13 = some (word c.q.n) := by
    simp (disch := decide) only [t32,t31,t30,t29,t28,t27,t26,advance_other,proceeded,redirected,store_other,stored_other]
    exact d.len
  have r15at32 : t32.regs.get? .x15 = some (c.dst+40) := by
    simp (disch := decide) only [t32,t31,t30,t29,advance_other,proceeded,redirected,store_other,stored_other]
    exact r15at28
  refine ⟨t32,?_,⟨l32,r11at32,r12at32,r13at32,r15at32,?_⟩,rfl⟩
  · exact edge25 (edge26 (edge27 (edge28 (edge29 (edge30 (edge31 (.done _)))))))
  · intro x hx
    exact (frozen x hx).trans (d.frozen x hx)

end Libp2p.PeerTopic.RISCV64
