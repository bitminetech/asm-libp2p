import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.CtlIdontwantRISCV64Invariant
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.CtlIdontwant.RISCV64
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

variable {i j : Fin 120}

variable {prev : Word} {z : Machine}

theorem simTenth {n : Nat} {k : Word} {a : Word} {x : UInt8} (e : Boundary c p s)
    (data : ∀ k, k < c.q.input.length → (p.view z).byteAt (source c.q c.request+word k) = byteAt c.q k) (_h : Fits c.q n)
    (inv : Inv prev z c p s t n (.scan k 9 a)) (h0 : n < c.q.input.length) (h1 : byteAt c.q n = x.toBitVec) (h2 : x = 0) :
    ∃ u, Segment c.base c.caller t (blockTrace c ⟨.tenth,n⟩) u ∧ Inv prev z c p s u (n+1) (.parsed k a) := by
  have l0 : Live c p s t 17 := inv.live
  obtain ⟨old13,old28,old29,old14,old15⟩ := inv.regs
  have := e.valid.count
  unfold Fits at _h
  have less : word n < word c.q.input.length ↔ n < c.q.input.length := by
    simp [BitVec.lt_def,word,Nat.mod_eq_of_lt (show n < 2^64 by omega),
      Nat.mod_eq_of_lt (show c.q.input.length < 2^64 by omega)]
  have v13at0 : t.regs.get? .x13 = some (word n) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old14,old15]
  have v28at0 : t.regs.get? .x28 = some (word c.q.input.length) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old14,old15]
  have ex0 := branch17 e l0 v13at0 v28at0
  have dec0 : ¬(¬(word n) < (word c.q.input.length)) := by exact fun hn => hn (less.mpr h0)
  dsimp only at ex0
  rw [if_neg dec0] at ex0
  let m1 := proceed c.base 17 t
  obtain ⟨edge0,l1⟩ := l0.fall (j:=18) e rfl ex0
  have v10at1 : m1.regs.get? .x10 = some (source c.q c.request) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old14,old15]
  have v13at1 : m1.regs.get? .x13 = some (word n) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old14,old15]
  have ex1 := Observed.RISCV64.execute_add (prepared c.base 18 m1) _ (.Regidx 13) (.Regidx 10) (.Regidx 5) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans v10at1)) (reg13 _ _ ((prepare_read (by decide)).trans v13at1)) (put5 _ _)
  let m2 := advanceRegister c.base 18 m1 .x5 ((source c.q c.request) + (word n))
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=19) e .x5 ((source c.q c.request) + (word n)) rfl (by decide) rfl ex1
  have v5at2 : m2.regs.get? .x5 = some ((source c.q c.request) + (word n)) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old14,old15]
  have ok2 : c.readable (source c.q c.request+word n) 1 := .inr ⟨rfl,n,h0,rfl⟩
  have readProof2 : (p.view m2).byteAt (source c.q c.request+word n) = x.toBitVec :=
    (viewEq (t:=m2) (m:=z) p inv.mem _).trans ((data n h0).trans h1)
  let m3 := advanceRegister c.base 19 m2 .x16 (x.toBitVec.setWidth 64)
  obtain ⟨edge2,l3⟩ := l2.loadByte (j:=20) (ptr:=(source c.q c.request) + (word n)) e 0 rfl ok2
    (BitVec.add_zero _) v5at2 readProof2 rfl
  have obs2 : Recorded c (event c.base 19 (some (source c.q c.request+word n,1))) m2 m3 := by
    apply edge2.recorded
    change event c.base 19 ((m2.regs.get? .x5).map (fun y => (y + (0#64),1))) = _
    rw [v5at2]; simp
  have v13at3 : m3.regs.get? .x13 = some (word n) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old14,old15]
  have ex3 := Observed.RISCV64.execute_addi (prepared c.base 20 m3) _ (.Regidx 13) (.Regidx 13) 1 _
    (reg13 _ _ ((prepare_read (by decide)).trans v13at3)) (put13 _ _)
  let m4 := advanceRegister c.base 20 m3 .x13 ((word n) + 1#64)
  obtain ⟨edge3,l4⟩ := l3.writeReg (j:=21) e .x13 ((word n) + 1#64) rfl (by decide) rfl ex3
  have ex4 := Observed.RISCV64.execute_addi (prepared c.base 21 m4) _ (.Regidx 0) (.Regidx 5) 63 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 21 m4) = .ok 0#64 _ from rfl) (put5 _ _)
  rw [BitVec.zero_add] at ex4
  let m5 := advanceRegister c.base 21 m4 .x5 (63#64)
  obtain ⟨edge4,l5⟩ := l4.writeReg (j:=22) e .x5 (63#64) rfl (by decide) rfl ex4
  have v14at5 : m5.regs.get? .x14 = some (63#64) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old14,old15]
  have v5at5 : m5.regs.get? .x5 = some (63#64) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old14,old15]
  have ex5 := branch22 e l5 v14at5 v5at5
  have dec5 : (63#64) = (63#64) := by rfl
  dsimp only at ex5
  rw [if_pos dec5] at ex5
  let m6 := redirect c.base 22 31 m5
  obtain ⟨edge5,l6⟩ := l5.taken (j:=31) e ex5
  have v16at6 : m6.regs.get? .x16 = some (x.toBitVec.setWidth 64) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old14,old15]
  have ex6 := branch31 e l6 v16at6
  have dec6 : ¬((x.toBitVec.setWidth 64) ≠ (0#64)) := by rw [h2];decide
  dsimp only at ex6
  rw [if_neg dec6] at ex6
  let m7 := proceed c.base 31 m6
  obtain ⟨edge6,l7⟩ := l6.fall (j:=32) e rfl ex6
  refine ⟨m7,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (obs2 (edge3.recorded rfl (edge4.recorded rfl (edge5.recorded rfl (edge6.recorded rfl (.done _)))))))
  refine ⟨l7,?_,?_,?_,?_,?_⟩
  · exact inv.mem
  all_goals simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old14,old15,atStage,source,scalarResult,empty,invalid,BitVec.add_zero,BitVec.zero_add,addByte,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,nextIndex n]
  all_goals repeat' first | exact True.intro | apply And.intro | rfl

end Libp2p.CtlIdontwant.RISCV64
