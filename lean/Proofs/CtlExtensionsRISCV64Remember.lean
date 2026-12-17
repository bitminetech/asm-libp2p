import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.CtlExtensionsRISCV64Selection
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.CtlExtensions.RISCV64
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
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {i j : Fin 95}

theorem simRemember {n : Nat} {o : Response} {prev : Word} (e : Boundary c p s)
    (inv : Inv prev c p s t n (.report o)) (d0 : o.found = 1) (d1 : o.key = 80) :
    ∃ u, Segment c.base c.caller t (decisionTrace c .remember) u ∧ After c p s u o prev (some o.value) := by
  have l0 : Live c p s t 78 := inv.live
  obtain ⟨old28,old29,old14,old15,old13⟩ := inv.regs
  have ex0 := Observed.RISCV64.execute_addi (prepared c.base 78 t) _ (.Regidx 0) (.Regidx 5) 1 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 78 t) = .ok 0#64 _ from rfl) (put5 _ _)
  rw [BitVec.zero_add] at ex0
  let m1 := advanceRegister c.base 78 t .x5 (1#64)
  obtain ⟨edge0,l1⟩ := l0.writeReg (j:=79) e .x5 (1#64) rfl (by decide) rfl ex0
  have v28at1 : m1.regs.get? .x28 = some (o.found) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old28,old29,old14,old15,old13]
  have v5at1 : m1.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old28,old29,old14,old15,old13]
  have ex1 := branch79 e l1 v28at1 v5at1
  have dec1 : ¬((o.found) ≠ (1#64)) := by exact fun hn => hn d0
  dsimp only at ex1
  rw [if_neg dec1] at ex1
  let m2 := proceed c.base 79 m1
  obtain ⟨edge1,l2⟩ := l1.fall (j:=80) e rfl ex1
  have ex2 := Observed.RISCV64.execute_addi (prepared c.base 80 m2) _ (.Regidx 0) (.Regidx 5) 80 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 80 m2) = .ok 0#64 _ from rfl) (put5 _ _)
  rw [BitVec.zero_add] at ex2
  let m3 := advanceRegister c.base 80 m2 .x5 (80#64)
  obtain ⟨edge2,l3⟩ := l2.writeReg (j:=81) e .x5 (80#64) rfl (by decide) rfl ex2
  have v29at3 : m3.regs.get? .x29 = some (o.key) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old28,old29,old14,old15,old13]
  have v5at3 : m3.regs.get? .x5 = some (80#64) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old28,old29,old14,old15,old13]
  have ex3 := branch81 e l3 v29at3 v5at3
  have dec3 : ¬((o.key) ≠ (80#64)) := by exact fun hn => hn d1
  dsimp only at ex3
  rw [if_neg dec3] at ex3
  let m4 := proceed c.base 81 m3
  obtain ⟨edge3,l4⟩ := l3.fall (j:=82) e rfl ex3
  have v14at4 : m4.regs.get? .x14 = some (o.value) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old28,old29,old14,old15,old13]
  have ex4 := Observed.RISCV64.execute_addi (prepared c.base 82 m4) _ (.Regidx 14) (.Regidx 12) 0 _
    (reg14 _ _ ((prepare_read (by decide)).trans v14at4)) (put12 _ _)
  let m5 := advanceRegister c.base 82 m4 .x12 ((o.value) + 0#64)
  obtain ⟨edge4,l5⟩ := l4.writeReg (j:=83) e .x12 ((o.value) + 0#64) rfl (by decide) rfl ex4
  have v11at5 : m5.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old28,old29,old14,old15,old13]
  have ok5 : c.readable (c.actions+8) 8 := .inl ⟨rfl,(.inr (.inl rfl))⟩
  let m6 := advanceRegister c.base 83 m5 .x28 (word c.q.input.length)
  obtain ⟨edge5,l6⟩ := l5.load (j:=84) (ptr:=c.actions) (a:=c.actions+8) (word:=word c.q.input.length) e
    (.Regidx 11) (.Regidx 28) 8 .x28 (fun w => w) rfl ok5 (alignRead e ok5) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at5)) ((mapped_equal (w:=p.view s) 8 (fun _ _ => viewEq (t:=m5) (m:=s) p inv.mem _)).trans e.inputs.2.1) put28 rfl (by decide) rfl
  have obs5 : Recorded c (event c.base 83 (some (c.actions+8,8))) m5 m6 := by
    apply edge5.recorded
    change event c.base 83 ((m5.regs.get? .x11).map (fun y => (y + (8#64),8))) = _
    rw [v11at5]; rfl
  have ex6 := Observed.RISCV64.execute_addi (prepared c.base 84 m6) _ (.Regidx 0) (.Regidx 29) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 84 m6) = .ok 0#64 _ from rfl) (put29 _ _)
  rw [BitVec.zero_add] at ex6
  let m7 := advanceRegister c.base 84 m6 .x29 (0#64)
  obtain ⟨edge6,l7⟩ := l6.writeReg (j:=85) e .x29 (0#64) rfl (by decide) rfl ex6
  let m8 := redirect c.base 85 10 m7
  obtain ⟨edge7,l8⟩ := l7.taken (j:=10) e (jump85 e l7)
  have ex8 := Observed.RISCV64.execute_addi (prepared c.base 10 m8) _ (.Regidx 0) (.Regidx 14) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 10 m8) = .ok 0#64 _ from rfl) (put14 _ _)
  rw [BitVec.zero_add] at ex8
  let m9 := advanceRegister c.base 10 m8 .x14 (0#64)
  obtain ⟨edge8,l9⟩ := l8.writeReg (j:=11) e .x14 (0#64) rfl (by decide) rfl ex8
  have ex9 := Observed.RISCV64.execute_addi (prepared c.base 11 m9) _ (.Regidx 0) (.Regidx 15) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 11 m9) = .ok 0#64 _ from rfl) (put15 _ _)
  rw [BitVec.zero_add] at ex9
  let m10 := advanceRegister c.base 11 m9 .x15 (0#64)
  obtain ⟨edge9,l10⟩ := l9.writeReg (j:=12) e .x15 (0#64) rfl (by decide) rfl ex9
  refine ⟨m10,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (edge2.recorded rfl (edge3.recorded rfl (edge4.recorded rfl (obs5 (edge6.recorded rfl (edge7.recorded rfl (edge8.recorded rfl (edge9.recorded rfl (.done _))))))))))
  simp only [After]
  refine ⟨l10,?_,?_,?_,?_,?_⟩
  · exact inv.mem
  all_goals simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old28,old29,old14,old15,old13,atStage,source,word,BitVec.ofNat_toNat,BitVec.add_zero]
  all_goals repeat' first | exact True.intro | apply And.intro | rfl

end Libp2p.CtlExtensions.RISCV64
