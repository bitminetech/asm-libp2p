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

theorem simHit {n : Nat} {o : Response} (e : Boundary c p s)
    (inv : Inv c p s t n (.report o)) (d0 : o.found = 1) (d1 : o.key &&& 7 = 2) (d2 : o.key >>> 3 = c.q.wanted) :
    ∃ u, Segment c.base c.caller t (decisionTrace c .hit) u ∧ After c p s u o (some ⟨o.value,o.length⟩) := by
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
  have dec5 : ¬((((o.key) + 0#64) &&& 7#64) ≠ (2#64)) := by exact fun hn => hn (by simpa only [BitVec.add_zero] using d1)
  dsimp only at ex5
  rw [if_neg dec5] at ex5
  let m6 := proceed c.base 79 m5
  obtain ⟨edge5,l6⟩ := l5.fall (j:=80) e rfl ex5
  have v29at6 : m6.regs.get? .x29 = some (o.key) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13]
  have ex6 := execute_srli (prepared c.base 80 m6) _ (.Regidx 29) (.Regidx 29) _
    (reg29 _ _ ((prepare_read (by decide)).trans v29at6)) (put29 _ _)
  let m7 := advanceRegister c.base 80 m6 .x29 ((o.key) >>> (3 : Nat))
  obtain ⟨edge6,l7⟩ := l6.writeReg (j:=81) e .x29 ((o.key) >>> (3 : Nat)) rfl (by decide) rfl ex6
  have v11at7 : m7.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13]
  have ok7 : c.readable (c.actions+16) 8 := .inl ⟨rfl,(.inr (.inr rfl))⟩
  let m8 := advanceRegister c.base 81 m7 .x17 (c.q.wanted)
  obtain ⟨edge7,l8⟩ := l7.load (j:=82) (ptr:=c.actions) (a:=c.actions+16) (word:=c.q.wanted) e
    (.Regidx 11) (.Regidx 17) 16 .x17 (fun w => w) rfl ok7 (alignRead e ok7) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at7)) ((mapped_equal (w:=p.view s) 8 (fun _ _ => viewEq (t:=m7) (m:=s) p inv.mem _)).trans e.wanted) put17 rfl (by decide) rfl
  have obs7 : Recorded c (event c.base 81 (some (c.actions+16,8))) m7 m8 := by
    apply edge7.recorded
    change event c.base 81 ((m7.regs.get? .x11).map (fun y => (y + (16#64),8))) = _
    rw [v11at7]; rfl
  have v29at8 : m8.regs.get? .x29 = some ((o.key) >>> (3 : Nat)) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13]
  have v17at8 : m8.regs.get? .x17 = some (c.q.wanted) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13]
  have ex8 := branch82 e l8 v29at8 v17at8
  have dec8 : ((o.key) >>> (3 : Nat)) = (c.q.wanted) := by exact d2
  dsimp only at ex8
  rw [if_pos dec8] at ex8
  let m9 := redirect c.base 82 88 m8
  obtain ⟨edge8,l9⟩ := l8.taken (j:=88) e ex8
  refine ⟨m9,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (edge2.recorded rfl (edge3.recorded rfl (edge4.recorded rfl (edge5.recorded rfl (edge6.recorded rfl (obs7 (edge8.recorded rfl (.done _)))))))))
  simp only [After]
  refine ⟨l9,?_,?_,?_,?_⟩
  · exact inv.mem
  all_goals simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13,atStage,source,scalarResult,empty,invalid,BitVec.add_zero,BitVec.zero_add,addByte,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,noneFound,word,BitVec.ofNat_toNat]
  all_goals repeat' first | exact True.intro | apply And.intro | rfl

end Libp2p.FieldBytes.RISCV64
