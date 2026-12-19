import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.PbNextRISCV64Invariant
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.PbNext.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30 reg31 put31)
set_option maxRecDepth 100000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {i j : Fin 85}

theorem stored {m : Machine} (h : t.mem = m.mem) (base : Address) (i : Fin 85)
    (a v : Word) (p : Mapping) :
    (storeAdvanced p base i t a v).mem = (storeWord p m a v).mem :=
  storeEq h a v p

theorem storedWire {m : Machine} (h : t.mem = m.mem) (base : Address)
    (a v : Word) (p : Mapping) :
    (storeAdvanced p base 79 t a ((v+0#64) &&& 7#64)).mem =
      (storeWord p m a (v &&& 7)).mem := by
  rw [BitVec.add_zero]
  exact stored h base 79 a (v &&& 7) p

theorem finishCheck {n : Nat} (e : Boundary c p s)
    (inv : Inv c p s t n (.report (reference c.q))) :
    ∃ u, Segment c.base c.caller t (endPath c) u ∧ Reach p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = (result c p s).mem := by
  have l0 : Live c p s t 74 := inv.live
  obtain ⟨old28,old29,old14,old15,old13⟩ := inv.regs
  have v29at0 : t.regs.get? .x29 = some ((reference c.q).key) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13]
  have ex0 := Observed.RISCV64.execute_addi (prepared c.base 74 t) _ (.Regidx 29) (.Regidx 16) 0 _
    (reg29 _ _ ((prepare_read (by decide)).trans v29at0)) (put16 _ _)
  let m1 := advanceRegister c.base 74 t .x16 (((reference c.q).key) + 0#64)
  obtain ⟨edge0,l1⟩ := l0.writeReg (j:=75) e .x16 (((reference c.q).key) + 0#64) rfl (by decide) rfl ex0
  have v16at1 : m1.regs.get? .x16 = some (((reference c.q).key) + 0#64) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13]
  have ex1 := ShellSize.RISCV64.execute_andi (prepared c.base 75 m1) _ (.Regidx 16) (.Regidx 16) 7 _
    (reg16 _ _ ((prepare_read (by decide)).trans v16at1)) (put16 _ _)
  let m2 := advanceRegister c.base 75 m1 .x16 ((((reference c.q).key) + 0#64) &&& 7#64)
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=76) e .x16 ((((reference c.q).key) + 0#64) &&& 7#64) rfl (by decide) rfl ex1
  have v29at2 : m2.regs.get? .x29 = some ((reference c.q).key) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13]
  have ex2 := execute_srli (prepared c.base 76 m2) _ (.Regidx 29) (.Regidx 29) _
    (reg29 _ _ ((prepare_read (by decide)).trans v29at2)) (put29 _ _)
  let m3 := advanceRegister c.base 76 m2 .x29 (((reference c.q).key) >>> (3 : Nat))
  obtain ⟨edge2,l3⟩ := l2.writeReg (j:=77) e .x29 (((reference c.q).key) >>> (3 : Nat)) rfl (by decide) rfl ex2
  have v11at3 : m3.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13]
  have v28at3 : m3.regs.get? .x28 = some ((reference c.q).found) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13]
  have ok3 : c.writable (c.actions) := (.inl rfl)
  let m4 := storeAdvanced p c.base 77 m3 (c.actions) ((reference c.q).found)
  obtain ⟨edge3,l4⟩ := l3.store (j:=78) (word:=(reference c.q).found) (ptr:=c.actions) (a:=c.actions) e
    (.Regidx 28) (.Regidx 11) 0 rfl ok3 (alignWrite e ok3) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans v11at3)) (reg28 _ _ ((prepare_read (by decide)).trans v28at3)) rfl
  have obs3 : Recorded c (event c.base 77 (some (c.actions,8))) m3 m4 := by
    apply edge3.recorded
    change event c.base 77 ((m3.regs.get? .x11).map (fun y => (y + (0#64),8))) = _
    rw [v11at3]; simp
  have v11at4 : m4.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13]
  have v29at4 : m4.regs.get? .x29 = some (((reference c.q).key) >>> (3 : Nat)) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13]
  have ok4 : c.writable (c.actions+8) := (.inr (.inl rfl))
  let m5 := storeAdvanced p c.base 78 m4 (c.actions+8) (((reference c.q).key) >>> (3 : Nat))
  obtain ⟨edge4,l5⟩ := l4.store (j:=79) (word:=((reference c.q).key) >>> (3 : Nat)) (ptr:=c.actions) (a:=c.actions+8) e
    (.Regidx 29) (.Regidx 11) 8 rfl ok4 (alignWrite e ok4) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at4)) (reg29 _ _ ((prepare_read (by decide)).trans v29at4)) rfl
  have obs4 : Recorded c (event c.base 78 (some (c.actions+8,8))) m4 m5 := by
    apply edge4.recorded
    change event c.base 78 ((m4.regs.get? .x11).map (fun y => (y + (8#64),8))) = _
    rw [v11at4]; rfl
  have v11at5 : m5.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13]
  have v16at5 : m5.regs.get? .x16 = some ((((reference c.q).key) + 0#64) &&& 7#64) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13]
  have ok5 : c.writable (c.actions+16) := (.inr (.inr (.inl rfl)))
  let m6 := storeAdvanced p c.base 79 m5 (c.actions+16) ((((reference c.q).key) + 0#64) &&& 7#64)
  obtain ⟨edge5,l6⟩ := l5.store (j:=80) (word:=(((reference c.q).key) + 0#64) &&& 7#64) (ptr:=c.actions) (a:=c.actions+16) e
    (.Regidx 16) (.Regidx 11) 16 rfl ok5 (alignWrite e ok5) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at5)) (reg16 _ _ ((prepare_read (by decide)).trans v16at5)) rfl
  have obs5 : Recorded c (event c.base 79 (some (c.actions+16,8))) m5 m6 := by
    apply edge5.recorded
    change event c.base 79 ((m5.regs.get? .x11).map (fun y => (y + (16#64),8))) = _
    rw [v11at5]; rfl
  have v11at6 : m6.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13]
  have v14at6 : m6.regs.get? .x14 = some ((reference c.q).value) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13]
  have ok6 : c.writable (c.actions+24) := (.inr (.inr (.inr (.inl rfl))))
  let m7 := storeAdvanced p c.base 80 m6 (c.actions+24) ((reference c.q).value)
  obtain ⟨edge6,l7⟩ := l6.store (j:=81) (word:=(reference c.q).value) (ptr:=c.actions) (a:=c.actions+24) e
    (.Regidx 14) (.Regidx 11) 24 rfl ok6 (alignWrite e ok6) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at6)) (reg14 _ _ ((prepare_read (by decide)).trans v14at6)) rfl
  have obs6 : Recorded c (event c.base 80 (some (c.actions+24,8))) m6 m7 := by
    apply edge6.recorded
    change event c.base 80 ((m6.regs.get? .x11).map (fun y => (y + (24#64),8))) = _
    rw [v11at6]; rfl
  have v11at7 : m7.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13]
  have v15at7 : m7.regs.get? .x15 = some ((reference c.q).length) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13]
  have ok7 : c.writable (c.actions+32) := (.inr (.inr (.inr (.inr (.inl rfl)))))
  let m8 := storeAdvanced p c.base 81 m7 (c.actions+32) ((reference c.q).length)
  obtain ⟨edge7,l8⟩ := l7.store (j:=82) (word:=(reference c.q).length) (ptr:=c.actions) (a:=c.actions+32) e
    (.Regidx 15) (.Regidx 11) 32 rfl ok7 (alignWrite e ok7) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at7)) (reg15 _ _ ((prepare_read (by decide)).trans v15at7)) rfl
  have obs7 : Recorded c (event c.base 81 (some (c.actions+32,8))) m7 m8 := by
    apply edge7.recorded
    change event c.base 81 ((m7.regs.get? .x11).map (fun y => (y + (32#64),8))) = _
    rw [v11at7]; rfl
  have v11at8 : m8.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13]
  have v13at8 : m8.regs.get? .x13 = some ((reference c.q).next) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13]
  have ok8 : c.writable (c.actions+40) := (.inr (.inr (.inr (.inr (.inr rfl)))))
  let m9 := storeAdvanced p c.base 82 m8 (c.actions+40) ((reference c.q).next)
  obtain ⟨edge8,l9⟩ := l8.store (j:=83) (word:=(reference c.q).next) (ptr:=c.actions) (a:=c.actions+40) e
    (.Regidx 13) (.Regidx 11) 40 rfl ok8 (alignWrite e ok8) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at8)) (reg13 _ _ ((prepare_read (by decide)).trans v13at8)) rfl
  have obs8 : Recorded c (event c.base 82 (some (c.actions+40,8))) m8 m9 := by
    apply edge8.recorded
    change event c.base 82 ((m8.regs.get? .x11).map (fun y => (y + (40#64),8))) = _
    rw [v11at8]; rfl
  have ex9 := Observed.RISCV64.execute_addi (prepared c.base 83 m9) _ (.Regidx 0) (.Regidx 10) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 83 m9) = .ok 0#64 _ from rfl) (put10 _ _)
  rw [BitVec.zero_add] at ex9
  let m10 := advanceRegister c.base 83 m9 .x10 (0#64)
  obtain ⟨edge9,l10⟩ := l9.writeReg (j:=84) e .x10 (0#64) rfl (by decide) rfl ex9
  have link := (l10.stable.registers .x1 rfl).trans e.returnPtr
  have prep : Reach p s (prepared c.base 84 m10) := l10.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 84 m10) c.caller (sequentialTarget c.base 84)
    (by rw [prepare_read (by decide)]; exact link) (read_put _ _ _) e.returnEven
    (e.profile _ prep.toStable).1 (e.profile _ prep.toStable).2
  let m11 := returns c.base c.caller m10
  have edge10 : Edge c 84 m10 m11 := l10.step e ret (read_put _ _ _)
  refine ⟨m11,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (edge2.recorded rfl (obs3 (obs4 (obs5 (obs6 (obs7 (obs8 (edge9.recorded rfl (edge10.recorded rfl (.done _)))))))))))
  refine ⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,?_⟩
  · exact (read_put_other _ _ _ _ (by decide : Register.x10 ≠ .PC)).trans
      ((read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)).trans
      ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  · have h3 : m3.mem = s.mem := inv.mem
    have h4 : m4.mem = (storeWord p s (c.actions) ((reference c.q).found)).mem := stored h3 c.base 77 (c.actions) ((reference c.q).found) p
    have h5 : m5.mem = (storeWord p (storeWord p s (c.actions) ((reference c.q).found)) (c.actions+8) ((reference c.q).key >>> 3)).mem := stored h4 c.base 78 (c.actions+8) ((reference c.q).key >>> 3) p
    have h6 : m6.mem = (storeWord p (storeWord p (storeWord p s (c.actions) ((reference c.q).found)) (c.actions+8) ((reference c.q).key >>> 3)) (c.actions+16) ((reference c.q).key &&& 7)).mem := storedWire h5 c.base (c.actions+16) (reference c.q).key p
    have h7 : m7.mem = (storeWord p (storeWord p (storeWord p (storeWord p s (c.actions) ((reference c.q).found)) (c.actions+8) ((reference c.q).key >>> 3)) (c.actions+16) ((reference c.q).key &&& 7)) (c.actions+24) ((reference c.q).value)).mem := stored h6 c.base 80 (c.actions+24) ((reference c.q).value) p
    have h8 : m8.mem = (storeWord p (storeWord p (storeWord p (storeWord p (storeWord p s (c.actions) ((reference c.q).found)) (c.actions+8) ((reference c.q).key >>> 3)) (c.actions+16) ((reference c.q).key &&& 7)) (c.actions+24) ((reference c.q).value)) (c.actions+32) ((reference c.q).length)).mem := stored h7 c.base 81 (c.actions+32) ((reference c.q).length) p
    have h9 : m9.mem = (storeWord p (storeWord p (storeWord p (storeWord p (storeWord p (storeWord p s (c.actions) ((reference c.q).found)) (c.actions+8) ((reference c.q).key >>> 3)) (c.actions+16) ((reference c.q).key &&& 7)) (c.actions+24) ((reference c.q).value)) (c.actions+32) ((reference c.q).length)) (c.actions+40) ((reference c.q).next)).mem := stored h8 c.base 82 (c.actions+40) ((reference c.q).next) p
    exact h9

end Libp2p.PbNext.RISCV64
