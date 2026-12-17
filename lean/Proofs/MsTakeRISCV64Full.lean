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

theorem simFull {j : Nat}  (e : Boundary c p s) (h : Fits c.q j)
    (inv : Inv c p s t j (.outer)) (more : j < c.q.incoming.length) (full : ¬size c.q j < c.q.capacity) :
    ∃ u, Segment c.base c.caller t (blockTrace c ⟨.full,j,0⟩) u ∧ Inv c p s u j (.report none .invalid) := by
  have l0 : Live c p s t 8 := inv.live
  have mem : t.mem = (data c p s j).mem := inv.mem
  have cl := e.valid.count
  have jl := h.1
  have moreEq : word j < word c.q.incoming.length ↔ j < c.q.incoming.length := by
    simp [word,BitVec.lt_def,Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (show c.q.incoming.length < 2^64 by omega)]
  have sl := smallSize e.valid h
  have cp := e.valid.capacity
  have roomEq : word (size c.q j) < word c.q.capacity ↔ size c.q j < c.q.capacity := by
    simp [word,BitVec.lt_def,Nat.mod_eq_of_lt (show size c.q j < 2^64 by omega),
      Nat.mod_eq_of_lt (show c.q.capacity < 2^64 by omega)]
  have v13at0 : t.regs.get? .x13 = some (word j) := by
    simp (disch := decide) only [advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29]
  have v15at0 : t.regs.get? .x15 = some (word c.q.incoming.length) := by
    simp (disch := decide) only [advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29]
  have ex0 := branch8 e l0 v13at0 v15at0
  have dec0 : ¬(¬(word j) < (word c.q.incoming.length)) := by rw [moreEq]; exact fun hn => hn more
  dsimp only at ex0
  rw [if_neg dec0] at ex0
  let m1 := proceed c.base 8 t
  obtain ⟨h0,l1⟩ := l0.fall (j:=9) e rfl ex0
  have v14at1 : m1.regs.get? .x14 = some (word (size c.q j)) := by
    simp (disch := decide) only [m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29]
  have v16at1 : m1.regs.get? .x16 = some (word c.q.capacity) := by
    simp (disch := decide) only [m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29]
  have ex1 := branch9 e l1 v14at1 v16at1
  have dec1 : ¬(word (size c.q j)) < (word c.q.capacity) := by rw [roomEq]; exact full
  dsimp only at ex1
  rw [if_pos dec1] at ex1
  let m2 := redirect c.base 9 51 m1
  obtain ⟨h1,l2⟩ := l1.taken (j:=51) e ex1
  have ex2 := Observed.RISCV64.execute_addi (prepared c.base 51 m2) _ (.Regidx 0) (.Regidx 31) 2 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 51 m2) = .ok 0#64 _ from rfl) (put31 _ _)
  rw [BitVec.zero_add] at ex2
  let m3 := advanceRegister c.base 51 m2 .x31 (2#64)
  obtain ⟨h2,l3⟩ := l2.writeReg (j:=52) e .x31 (2#64) rfl (by decide) rfl ex2
  refine ⟨m3,?_,?_⟩
  · exact h0.recorded rfl (h1.recorded rfl (h2.recorded rfl (.done _)))
  refine ⟨l3,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact mem
  all_goals simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,atStage,Outcome.code]
  all_goals repeat' first | exact True.intro | apply And.intro | rfl

end Libp2p.MsTake.RISCV64
