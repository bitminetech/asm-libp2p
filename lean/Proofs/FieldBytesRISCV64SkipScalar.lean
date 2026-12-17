import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.FieldBytesRISCV64Selection
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.FieldBytes.RISCV64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30 reg31 put31)
set_option maxRecDepth 100000
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {i j : Fin 92}

theorem simSkipScalar {n : Nat} {o : Response} (e : Boundary c p s)
    (inv : Inv c p s t n (.report o)) (d0 : o.found = 1) (d1 : o.key &&& 7 ≠ 2) :
    ∃ u, Segment c.base c.caller t (decisionTrace c .skipScalar) u ∧ After c p s u o (none) := by
  have l0 : Live c p s t 74 := inv.live
  obtain ⟨old28,old29,old14,old15,old13⟩ := inv.regs
  have ex0 := Observed.RISCV64.execute_addi (prepared c.base 74 t) _ (.Regidx 0) (.Regidx 5) 1 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 74 t) = .ok 0#64 _ from rfl) (put5 _ _)
  rw [BitVec.zero_add] at ex0
  let m1 := advanceRegister c.base 74 t .x5 (1#64)
  obtain ⟨edge0,l1⟩ := l0.writeReg (j:=75) e .x5 (1#64) rfl (by decide) rfl ex0
  have v28at1 : m1.regs.get? .x28 = some (o.found) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13]
  have v5at1 : m1.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13]
  have ex1 := branch75 e l1 v28at1 v5at1
  have dec1 : ¬((o.found) ≠ (1#64)) := by exact fun hn => hn d0
  dsimp only at ex1
  rw [if_neg dec1] at ex1
  let m2 := proceed c.base 75 m1
  obtain ⟨edge1,l2⟩ := l1.fall (j:=76) e rfl ex1
  have v29at2 : m2.regs.get? .x29 = some (o.key) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13]
  have ex2 := Observed.RISCV64.execute_addi (prepared c.base 76 m2) _ (.Regidx 29) (.Regidx 16) 0 _
    (reg29 _ _ ((prepare_read (by decide)).trans v29at2)) (put16 _ _)
  let m3 := advanceRegister c.base 76 m2 .x16 ((o.key) + 0#64)
  obtain ⟨edge2,l3⟩ := l2.writeReg (j:=77) e .x16 ((o.key) + 0#64) rfl (by decide) rfl ex2
  have v16at3 : m3.regs.get? .x16 = some ((o.key) + 0#64) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13]
  have ex3 := ShellSize.RISCV64.execute_andi (prepared c.base 77 m3) _ (.Regidx 16) (.Regidx 16) 7 _
    (reg16 _ _ ((prepare_read (by decide)).trans v16at3)) (put16 _ _)
  let m4 := advanceRegister c.base 77 m3 .x16 (((o.key) + 0#64) &&& 7#64)
  obtain ⟨edge3,l4⟩ := l3.writeReg (j:=78) e .x16 (((o.key) + 0#64) &&& 7#64) rfl (by decide) rfl ex3
  have ex4 := Observed.RISCV64.execute_addi (prepared c.base 78 m4) _ (.Regidx 0) (.Regidx 5) 2 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 78 m4) = .ok 0#64 _ from rfl) (put5 _ _)
  rw [BitVec.zero_add] at ex4
  let m5 := advanceRegister c.base 78 m4 .x5 (2#64)
  obtain ⟨edge4,l5⟩ := l4.writeReg (j:=79) e .x5 (2#64) rfl (by decide) rfl ex4
  have v16at5 : m5.regs.get? .x16 = some (((o.key) + 0#64) &&& 7#64) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13]
  have v5at5 : m5.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13]
  have ex5 := branch79 e l5 v16at5 v5at5
  have dec5 : (((o.key) + 0#64) &&& 7#64) ≠ (2#64) := by simpa only [BitVec.add_zero] using d1
  dsimp only at ex5
  rw [if_pos dec5] at ex5
  let m6 := redirect c.base 79 83 m5
  obtain ⟨edge5,l6⟩ := l5.taken (j:=83) e ex5
  have v11at6 : m6.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13]
  have ok6 : c.readable (c.actions+8) 8 := .inl ⟨rfl,(.inr (.inl rfl))⟩
  let m7 := advanceRegister c.base 83 m6 .x28 (word c.q.input.length)
  obtain ⟨edge6,l7⟩ := l6.load (j:=84) (ptr:=c.actions) (a:=c.actions+8) (word:=word c.q.input.length) e
    (.Regidx 11) (.Regidx 28) 8 .x28 (fun w => w) rfl ok6 (alignRead e ok6) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at6)) ((mapped_equal (w:=p.view s) 8 (fun _ _ => viewEq (t:=m6) (m:=s) p inv.mem _)).trans e.inputs.2.1) put28 rfl (by decide) rfl
  have obs6 : Recorded c (event c.base 83 (some (c.actions+8,8))) m6 m7 := by
    apply edge6.recorded
    change event c.base 83 ((m6.regs.get? .x11).map (fun y => (y + (8#64),8))) = _
    rw [v11at6]; rfl
  have ex7 := Observed.RISCV64.execute_addi (prepared c.base 84 m7) _ (.Regidx 0) (.Regidx 29) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 84 m7) = .ok 0#64 _ from rfl) (put29 _ _)
  rw [BitVec.zero_add] at ex7
  let m8 := advanceRegister c.base 84 m7 .x29 (0#64)
  obtain ⟨edge7,l8⟩ := l7.writeReg (j:=85) e .x29 (0#64) rfl (by decide) rfl ex7
  let m9 := redirect c.base 85 6 m8
  obtain ⟨edge8,l9⟩ := l8.taken (j:=6) e (jump85 e l8)
  have ex9 := Observed.RISCV64.execute_addi (prepared c.base 6 m9) _ (.Regidx 0) (.Regidx 14) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 6 m9) = .ok 0#64 _ from rfl) (put14 _ _)
  rw [BitVec.zero_add] at ex9
  let m10 := advanceRegister c.base 6 m9 .x14 (0#64)
  obtain ⟨edge9,l10⟩ := l9.writeReg (j:=7) e .x14 (0#64) rfl (by decide) rfl ex9
  have ex10 := Observed.RISCV64.execute_addi (prepared c.base 7 m10) _ (.Regidx 0) (.Regidx 15) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 7 m10) = .ok 0#64 _ from rfl) (put15 _ _)
  rw [BitVec.zero_add] at ex10
  let m11 := advanceRegister c.base 7 m10 .x15 (0#64)
  obtain ⟨edge10,l11⟩ := l10.writeReg (j:=8) e .x15 (0#64) rfl (by decide) rfl ex10
  refine ⟨m11,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (edge2.recorded rfl (edge3.recorded rfl (edge4.recorded rfl (edge5.recorded rfl (obs6 (edge7.recorded rfl (edge8.recorded rfl (edge9.recorded rfl (edge10.recorded rfl (.done _)))))))))))
  simp only [After]
  refine ⟨l11,?_,?_,?_,?_⟩
  · exact inv.mem
  all_goals simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13,atStage,source,scalarResult,empty,invalid,BitVec.add_zero,BitVec.zero_add,addByte,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,noneFound,word,BitVec.ofNat_toNat]
  all_goals repeat' first | exact True.intro | apply And.intro | rfl

end Libp2p.FieldBytes.RISCV64
