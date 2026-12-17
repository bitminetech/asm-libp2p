import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.MsTakeRISCV64Invariant
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.MsTake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30 reg31 put31)
set_option maxRecDepth 100000
set_option maxHeartbeats 1750000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {i j : Fin 56}

theorem simTerminal {j : Nat} {k : Nat} {a : Word} {x : UInt8} (e : Boundary c p s) (h : Fits c.q j)
    (inv : Inv c p s t j (.scan k a)) (early : k < 9) (inside : k < size c.q j) (byte : byteAt (prefixBytes c.q j) k = x.toBitVec) (test : x.toNat < 128) :
    ∃ u, Segment c.base c.caller t (blockTrace c ⟨.terminal,j,k⟩) u ∧ Inv c p s u j (.check (k+1) (VarintGet.addGroup x k a)) := by
  have l0 : Live c p s t 20 := inv.live
  have mem : t.mem = (data c p s j).mem := inv.mem
  obtain ⟨r5,r6,r7⟩ := inv.regs
  have sl := smallSize e.valid h
  have insideEq : word k < word (size c.q j) ↔ k < size c.q j := by
    simp [word,BitVec.lt_def,Nat.mod_eq_of_lt (show size c.q j < 2^64 by omega),Nat.mod_eq_of_lt (show k < 2^64 by omega)]
  have neTen : word k+1 ≠ 10#64 := by
    rw [← nextIndex]; intro eq
    have x := congrArg BitVec.toNat eq
    simp [word,Nat.mod_eq_of_lt (show k+1 < 2^64 by omega)] at x
    omega
  have sh : (word (7*k)).toNat % 64 = 7*k := by
    simp [word,Nat.mod_eq_of_lt (show 7*k < 2^64 by omega),Nat.mod_eq_of_lt (show 7*k < 64 by omega)]
  have v5at0 : t.regs.get? .x5 = some (word k) := by
    simp (disch := decide) only [advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r6,r7]
  have v14at0 : t.regs.get? .x14 = some (word (size c.q j)) := by
    simp (disch := decide) only [advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r6,r7]
  have ex0 := branch20 e l0 v5at0 v14at0
  have dec0 : ¬(¬(word k) < (word (size c.q j))) := by rw [insideEq]; exact fun hn => hn inside
  dsimp only at ex0
  rw [if_neg dec0] at ex0
  let m1 := proceed c.base 20 t
  obtain ⟨h0,l1⟩ := l0.fall (j:=21) e rfl ex0
  have v17at1 : m1.regs.get? .x17 = some (buffer c.state) := by
    simp (disch := decide) only [m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r6,r7]
  have v5at1 : m1.regs.get? .x5 = some (word k) := by
    simp (disch := decide) only [m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r6,r7]
  have ex1 := Observed.RISCV64.execute_add (prepared c.base 21 m1) _ (.Regidx 5) (.Regidx 17) (.Regidx 28) _ _
    (reg17 _ _ ((prepare_read (by decide)).trans v17at1)) (reg5 _ _ ((prepare_read (by decide)).trans v5at1)) (put28 _ _)
  let m2 := advanceRegister c.base 21 m1 .x28 ((buffer c.state) + (word k))
  obtain ⟨h1,l2⟩ := l1.writeReg (j:=22) e .x28 ((buffer c.state) + (word k)) rfl (by decide) rfl ex1
  have v28at2 : m2.regs.get? .x28 = some ((buffer c.state) + (word k)) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r6,r7]
  have ok2 : c.readable (buffer c.state+word k) 1 := .inr ⟨rfl,.inl ⟨k,Nat.lt_of_lt_of_le inside h.2,rfl⟩⟩
  have readProof2 : (p.view m2).byteAt (buffer c.state+word k) = x.toBitVec := (fromBuffer e h inside mem).trans byte
  let m3 := advanceRegister c.base 22 m2 .x28 ((x.toBitVec).setWidth 64)
  obtain ⟨h2,l3⟩ := l2.loadByte (j:=23) (ptr:=(buffer c.state) + (word k)) e 0 rfl ok2
    (BitVec.add_zero _) v28at2 readProof2 rfl
  have obs2 : Recorded c (event c.base 22 (some (buffer c.state+word k,1))) m2 m3 := by
    apply h2.recorded
    change event c.base 22 ((m2.regs.get? .x28).map (fun y => (y + (0#64),1))) = _
    rw [v28at2]; simp
  have v5at3 : m3.regs.get? .x5 = some (word k) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r6,r7]
  have ex3 := Observed.RISCV64.execute_addi (prepared c.base 23 m3) _ (.Regidx 5) (.Regidx 5) 1 _
    (reg5 _ _ ((prepare_read (by decide)).trans v5at3)) (put5 _ _)
  let m4 := advanceRegister c.base 23 m3 .x5 ((word k) + 1#64)
  obtain ⟨h3,l4⟩ := l3.writeReg (j:=24) e .x5 ((word k) + 1#64) rfl (by decide) rfl ex3
  have v5at4 : m4.regs.get? .x5 = some ((word k) + 1#64) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r6,r7]
  have v29at4 : m4.regs.get? .x29 = some (10#64) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r6,r7]
  have ex4 := branch24 e l4 v5at4 v29at4
  have dec4 : ¬(((word k) + 1#64) = (10#64)) := by exact neTen
  dsimp only at ex4
  rw [if_neg dec4] at ex4
  let m5 := proceed c.base 24 m4
  obtain ⟨h4,l5⟩ := l4.fall (j:=25) e rfl ex4
  have v28at5 : m5.regs.get? .x28 = some ((x.toBitVec).setWidth 64) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r6,r7]
  have ex5 := ShellSize.RISCV64.execute_andi (prepared c.base 25 m5) _ (.Regidx 28) (.Regidx 30) 127 _
    (reg28 _ _ ((prepare_read (by decide)).trans v28at5)) (put30 _ _)
  let m6 := advanceRegister c.base 25 m5 .x30 (((x.toBitVec).setWidth 64) &&& 127#64)
  obtain ⟨h5,l6⟩ := l5.writeReg (j:=26) e .x30 (((x.toBitVec).setWidth 64) &&& 127#64) rfl (by decide) rfl ex5
  have v30at6 : m6.regs.get? .x30 = some (((x.toBitVec).setWidth 64) &&& 127#64) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r6,r7]
  have v6at6 : m6.regs.get? .x6 = some (word (7*k)) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r6,r7]
  have ex6 := VarintGet.RISCV64.execute_sll (prepared c.base 26 m6) _ (.Regidx 6) (.Regidx 30) (.Regidx 30) _ _
    (reg30 _ _ ((prepare_read (by decide)).trans v30at6)) (reg6 _ _ ((prepare_read (by decide)).trans v6at6)) (put30 _ _)
  let m7 := advanceRegister c.base 26 m6 .x30 ((((x.toBitVec).setWidth 64) &&& 127#64) <<< ((word (7*k)).toNat % 64))
  obtain ⟨h6,l7⟩ := l6.writeReg (j:=27) e .x30 ((((x.toBitVec).setWidth 64) &&& 127#64) <<< ((word (7*k)).toNat % 64)) rfl (by decide) rfl ex6
  have v7at7 : m7.regs.get? .x7 = some (a) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r6,r7]
  have v30at7 : m7.regs.get? .x30 = some ((((x.toBitVec).setWidth 64) &&& 127#64) <<< ((word (7*k)).toNat % 64)) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r6,r7]
  have ex7 := Observed.RISCV64.execute_add (prepared c.base 27 m7) _ (.Regidx 30) (.Regidx 7) (.Regidx 7) _ _
    (reg7 _ _ ((prepare_read (by decide)).trans v7at7)) (reg30 _ _ ((prepare_read (by decide)).trans v30at7)) (put7 _ _)
  let m8 := advanceRegister c.base 27 m7 .x7 ((a) + ((((x.toBitVec).setWidth 64) &&& 127#64) <<< ((word (7*k)).toNat % 64)))
  obtain ⟨h7,l8⟩ := l7.writeReg (j:=28) e .x7 ((a) + ((((x.toBitVec).setWidth 64) &&& 127#64) <<< ((word (7*k)).toNat % 64))) rfl (by decide) rfl ex7
  have v6at8 : m8.regs.get? .x6 = some (word (7*k)) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r6,r7]
  have ex8 := Observed.RISCV64.execute_addi (prepared c.base 28 m8) _ (.Regidx 6) (.Regidx 6) 7 _
    (reg6 _ _ ((prepare_read (by decide)).trans v6at8)) (put6 _ _)
  let m9 := advanceRegister c.base 28 m8 .x6 ((word (7*k)) + 7#64)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=29) e .x6 ((word (7*k)) + 7#64) rfl (by decide) rfl ex8
  have v28at9 : m9.regs.get? .x28 = some ((x.toBitVec).setWidth 64) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r6,r7]
  have ex9 := ShellSize.RISCV64.execute_andi (prepared c.base 29 m9) _ (.Regidx 28) (.Regidx 28) 128 _
    (reg28 _ _ ((prepare_read (by decide)).trans v28at9)) (put28 _ _)
  let m10 := advanceRegister c.base 29 m9 .x28 (((x.toBitVec).setWidth 64) &&& 128#64)
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=30) e .x28 (((x.toBitVec).setWidth 64) &&& 128#64) rfl (by decide) rfl ex9
  have v28at10 : m10.regs.get? .x28 = some (((x.toBitVec).setWidth 64) &&& 128#64) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r6,r7]
  have ex10 := branch30 e l10 v28at10
  have dec10 : ¬((((x.toBitVec).setWidth 64) &&& 128#64) ≠ (0#64)) := by exact fun hx => (hiByte _).mp hx test
  dsimp only at ex10
  rw [if_neg dec10] at ex10
  let m11 := proceed c.base 30 m10
  obtain ⟨h10,l11⟩ := l10.fall (j:=31) e rfl ex10
  let m12 := redirect c.base 31 38 m11
  obtain ⟨h11,l12⟩ := l11.taken (j:=38) e (jump31 e l11)
  refine ⟨m12,?_,?_⟩
  · exact h0.recorded rfl (h1.recorded rfl (obs2 (h3.recorded rfl (h4.recorded rfl (h5.recorded rfl (h6.recorded rfl (h7.recorded rfl (h8.recorded rfl (h9.recorded rfl (h10.recorded rfl (h11.recorded rfl (.done _))))))))))))
  refine ⟨l12,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact mem
  all_goals simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,r5,r6,r7,atStage,Outcome.code,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,sh,nextIndex k,nextShift k]
  all_goals repeat' first | exact True.intro | apply And.intro | rfl

end Libp2p.MsTake.RISCV64
