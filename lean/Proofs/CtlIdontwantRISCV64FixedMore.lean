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

theorem simFixedMore {n : Nat} {k : Word} {a : Word} {j : Nat} {w : Nat} {x : UInt8} (e : Boundary c p s)
    (data : ∀ k, k < c.q.input.length → (p.view z).byteAt (source c.q c.request+word k) = byteAt c.q k) (_h : Fits c.q n)
    (inv : Inv prev z c p s t n (.fixed k w j a)) (h0 : n < c.q.input.length) (h1 : byteAt c.q n = x.toBitVec) (h2 : j < 8) (h3 : w ≤ 8) (h4 : j+1 ≠ w) :
    ∃ u, Segment c.base c.caller t (blockTrace c ⟨.fixedMore,n⟩) u ∧ Inv prev z c p s u (n+1) (.fixed k w (j+1) (addByte x j a)) := by
  have l0 : Live c p s t 56 := inv.live
  obtain ⟨old13,old28,old29,old14,old15⟩ := inv.regs
  have sh : (word (8*j)).toNat % 64 = 8*j := by
    simp [word,Nat.mod_eq_of_lt (show 8*j < 2^64 by omega),Nat.mod_eq_of_lt (show 8*j < 64 by omega)]
  have v10at0 : t.regs.get? .x10 = some (source c.q c.request) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old14,old15]
  have v13at0 : t.regs.get? .x13 = some (word n) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old14,old15]
  have ex0 := Observed.RISCV64.execute_add (prepared c.base 56 t) _ (.Regidx 13) (.Regidx 10) (.Regidx 5) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans v10at0)) (reg13 _ _ ((prepare_read (by decide)).trans v13at0)) (put5 _ _)
  let m1 := advanceRegister c.base 56 t .x5 ((source c.q c.request) + (word n))
  obtain ⟨edge0,l1⟩ := l0.writeReg (j:=57) e .x5 ((source c.q c.request) + (word n)) rfl (by decide) rfl ex0
  have v5at1 : m1.regs.get? .x5 = some ((source c.q c.request) + (word n)) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old14,old15]
  have ok1 : c.readable (source c.q c.request+word n) 1 := .inr ⟨rfl,n,h0,rfl⟩
  have readProof1 : (p.view m1).byteAt (source c.q c.request+word n) = x.toBitVec :=
    (viewEq (t:=m1) (m:=z) p inv.mem _).trans ((data n h0).trans h1)
  let m2 := advanceRegister c.base 57 m1 .x16 (x.toBitVec.setWidth 64)
  obtain ⟨edge1,l2⟩ := l1.loadByte (j:=58) (ptr:=(source c.q c.request) + (word n)) e 0 rfl ok1
    (BitVec.add_zero _) v5at1 readProof1 rfl
  have obs1 : Recorded c (event c.base 57 (some (source c.q c.request+word n,1))) m1 m2 := by
    apply edge1.recorded
    change event c.base 57 ((m1.regs.get? .x5).map (fun y => (y + (0#64),1))) = _
    rw [v5at1]; simp
  have v16at2 : m2.regs.get? .x16 = some (x.toBitVec.setWidth 64) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old14,old15]
  have v14at2 : m2.regs.get? .x14 = some (word (8*j)) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old14,old15]
  have ex2 := VarintGet.RISCV64.execute_sll (prepared c.base 58 m2) _ (.Regidx 14) (.Regidx 16) (.Regidx 16) _ _
    (reg16 _ _ ((prepare_read (by decide)).trans v16at2)) (reg14 _ _ ((prepare_read (by decide)).trans v14at2)) (put16 _ _)
  let m3 := advanceRegister c.base 58 m2 .x16 ((x.toBitVec.setWidth 64) <<< ((word (8*j)).toNat % 64))
  obtain ⟨edge2,l3⟩ := l2.writeReg (j:=59) e .x16 ((x.toBitVec.setWidth 64) <<< ((word (8*j)).toNat % 64)) rfl (by decide) rfl ex2
  have v15at3 : m3.regs.get? .x15 = some (a) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old14,old15]
  have v16at3 : m3.regs.get? .x16 = some ((x.toBitVec.setWidth 64) <<< ((word (8*j)).toNat % 64)) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old14,old15]
  have ex3 := Observed.RISCV64.execute_add (prepared c.base 59 m3) _ (.Regidx 16) (.Regidx 15) (.Regidx 15) _ _
    (reg15 _ _ ((prepare_read (by decide)).trans v15at3)) (reg16 _ _ ((prepare_read (by decide)).trans v16at3)) (put15 _ _)
  let m4 := advanceRegister c.base 59 m3 .x15 ((a) + ((x.toBitVec.setWidth 64) <<< ((word (8*j)).toNat % 64)))
  obtain ⟨edge3,l4⟩ := l3.writeReg (j:=60) e .x15 ((a) + ((x.toBitVec.setWidth 64) <<< ((word (8*j)).toNat % 64))) rfl (by decide) rfl ex3
  have v13at4 : m4.regs.get? .x13 = some (word n) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old14,old15]
  have ex4 := Observed.RISCV64.execute_addi (prepared c.base 60 m4) _ (.Regidx 13) (.Regidx 13) 1 _
    (reg13 _ _ ((prepare_read (by decide)).trans v13at4)) (put13 _ _)
  let m5 := advanceRegister c.base 60 m4 .x13 ((word n) + 1#64)
  obtain ⟨edge4,l5⟩ := l4.writeReg (j:=61) e .x13 ((word n) + 1#64) rfl (by decide) rfl ex4
  have v14at5 : m5.regs.get? .x14 = some (word (8*j)) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old14,old15]
  have ex5 := Observed.RISCV64.execute_addi (prepared c.base 61 m5) _ (.Regidx 14) (.Regidx 14) 8 _
    (reg14 _ _ ((prepare_read (by decide)).trans v14at5)) (put14 _ _)
  let m6 := advanceRegister c.base 61 m5 .x14 ((word (8*j)) + 8#64)
  obtain ⟨edge5,l6⟩ := l5.writeReg (j:=62) e .x14 ((word (8*j)) + 8#64) rfl (by decide) rfl ex5
  have v14at6 : m6.regs.get? .x14 = some ((word (8*j)) + 8#64) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old14,old15]
  have v28at6 : m6.regs.get? .x28 = some (word (8*w)) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old14,old15]
  have ex6 := branch62 e l6 v14at6 v28at6
  have dec6 : ((word (8*j)) + 8#64) ≠ (word (8*w)) := by
    rw [show word (8*j)+8#64 = word (8*(j+1)) from (nextByte j).symm]; intro eq
    have x := congrArg BitVec.toNat eq
    simp [word,Nat.mod_eq_of_lt (show 8*(j+1) < 2^64 by omega),Nat.mod_eq_of_lt (show 8*w < 2^64 by omega)] at x
    omega
  dsimp only at ex6
  rw [if_pos dec6] at ex6
  let m7 := redirect c.base 62 56 m6
  obtain ⟨edge6,l7⟩ := l6.taken (j:=56) e ex6
  refine ⟨m7,?_,?_⟩
  · exact edge0.recorded rfl (obs1 (edge2.recorded rfl (edge3.recorded rfl (edge4.recorded rfl (edge5.recorded rfl (edge6.recorded rfl (.done _)))))))
  refine ⟨l7,?_,?_,?_,?_,?_⟩
  · exact inv.mem
  all_goals simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old14,old15,atStage,source,scalarResult,empty,invalid,BitVec.add_zero,BitVec.zero_add,addByte,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,sh,nextIndex n,nextByte j]
  all_goals repeat' first | exact True.intro | apply And.intro | rfl

end Libp2p.CtlIdontwant.RISCV64
