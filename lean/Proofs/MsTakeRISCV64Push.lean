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

theorem simPush {j : Nat}  (e : Boundary c p s) (h : Fits c.q j)
    (inv : Inv c p s t j (.outer)) (more : j < c.q.incoming.length) (room : size c.q j < c.q.capacity) :
    ∃ u, Segment c.base c.caller t (blockTrace c ⟨.push,j,0⟩) u ∧ Inv c p s u (j+1) (.scan 0 0) := by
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
  have dec1 : ¬(¬(word (size c.q j)) < (word c.q.capacity)) := by rw [roomEq]; exact fun hn => hn room
  dsimp only at ex1
  rw [if_neg dec1] at ex1
  let m2 := proceed c.base 9 m1
  obtain ⟨h1,l2⟩ := l1.fall (j:=10) e rfl ex1
  have v11at2 : m2.regs.get? .x11 = some (source c.q c.request) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29]
  have v13at2 : m2.regs.get? .x13 = some (word j) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29]
  have ex2 := Observed.RISCV64.execute_add (prepared c.base 10 m2) _ (.Regidx 13) (.Regidx 11) (.Regidx 28) _ _
    (reg11 _ _ ((prepare_read (by decide)).trans v11at2)) (reg13 _ _ ((prepare_read (by decide)).trans v13at2)) (put28 _ _)
  let m3 := advanceRegister c.base 10 m2 .x28 ((source c.q c.request) + (word j))
  obtain ⟨h2,l3⟩ := l2.writeReg (j:=11) e .x28 ((source c.q c.request) + (word j)) rfl (by decide) rfl ex2
  have v28at3 : m3.regs.get? .x28 = some ((source c.q c.request) + (word j)) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29]
  have ok3 : c.readable (source c.q c.request+word j) 1 := .inr ⟨rfl,.inr ⟨j,more,rfl⟩⟩
  have readProof3 : (p.view m3).byteAt (source c.q c.request+word j) = byteAt c.q.incoming j := fromMemory e h more mem
  let m4 := advanceRegister c.base 11 m3 .x28 ((byteAt c.q.incoming j).setWidth 64)
  obtain ⟨h3,l4⟩ := l3.loadByte (j:=12) (ptr:=(source c.q c.request) + (word j)) e 0 rfl ok3
    (BitVec.add_zero _) v28at3 readProof3 rfl
  have obs3 : Recorded c (event c.base 11 (some (source c.q c.request+word j,1))) m3 m4 := by
    apply h3.recorded
    change event c.base 11 ((m3.regs.get? .x28).map (fun y => (y + (0#64),1))) = _
    rw [v28at3]; simp
  have v17at4 : m4.regs.get? .x17 = some (buffer c.state) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29]
  have v14at4 : m4.regs.get? .x14 = some (word (size c.q j)) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29]
  have ex4 := Observed.RISCV64.execute_add (prepared c.base 12 m4) _ (.Regidx 14) (.Regidx 17) (.Regidx 30) _ _
    (reg17 _ _ ((prepare_read (by decide)).trans v17at4)) (reg14 _ _ ((prepare_read (by decide)).trans v14at4)) (put30 _ _)
  let m5 := advanceRegister c.base 12 m4 .x30 ((buffer c.state) + (word (size c.q j)))
  obtain ⟨h4,l5⟩ := l4.writeReg (j:=13) e .x30 ((buffer c.state) + (word (size c.q j))) rfl (by decide) rfl ex4
  have v30at5 : m5.regs.get? .x30 = some ((buffer c.state) + (word (size c.q j))) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29]
  have v28at5 : m5.regs.get? .x28 = some ((byteAt c.q.incoming j).setWidth 64) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29]
  let m6 := advanceByte p c.base m5 (buffer c.state+word (size c.q j)) (byteAt c.q.incoming j)
  obtain ⟨h5,l6⟩ := l5.storeByte e ⟨_,room,rfl⟩ (byteAt c.q.incoming j) v30at5 v28at5
  have obs5 : Recorded c (event c.base 13 (some (buffer c.state+word (size c.q j),1))) m5 m6 := by
    apply h5.recorded
    change event c.base 13 ((m5.regs.get? .x30).map (fun y => (y + (0#64),1))) = _
    rw [v30at5]; simp
  have v13at6 : m6.regs.get? .x13 = some (word j) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29]
  have ex6 := Observed.RISCV64.execute_addi (prepared c.base 14 m6) _ (.Regidx 13) (.Regidx 13) 1 _
    (reg13 _ _ ((prepare_read (by decide)).trans v13at6)) (put13 _ _)
  let m7 := advanceRegister c.base 14 m6 .x13 ((word j) + 1#64)
  obtain ⟨h6,l7⟩ := l6.writeReg (j:=15) e .x13 ((word j) + 1#64) rfl (by decide) rfl ex6
  have v14at7 : m7.regs.get? .x14 = some (word (size c.q j)) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29]
  have ex7 := Observed.RISCV64.execute_addi (prepared c.base 15 m7) _ (.Regidx 14) (.Regidx 14) 1 _
    (reg14 _ _ ((prepare_read (by decide)).trans v14at7)) (put14 _ _)
  let m8 := advanceRegister c.base 15 m7 .x14 ((word (size c.q j)) + 1#64)
  obtain ⟨h7,l8⟩ := l7.writeReg (j:=16) e .x14 ((word (size c.q j)) + 1#64) rfl (by decide) rfl ex7
  have v10at8 : m8.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29]
  have v14at8 : m8.regs.get? .x14 = some ((word (size c.q j)) + 1#64) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29]
  have ok8 : c.writable (c.state+8) := (.inl rfl)
  let m9 := storeAdvanced p c.base 16 m8 (c.state+8) ((word (size c.q j)) + 1#64)
  obtain ⟨h8,l9⟩ := l8.store (j:=17) (word:=(word (size c.q j)) + 1#64) (ptr:=c.state) (a:=c.state+8) e
    (.Regidx 14) (.Regidx 10) 8 rfl ok8 (alignWrite e ok8) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans v10at8)) (reg14 _ _ ((prepare_read (by decide)).trans v14at8)) rfl
  have obs8 : Recorded c (event c.base 16 (some (c.state+8,8))) m8 m9 := by
    apply h8.recorded
    change event c.base 16 ((m8.regs.get? .x10).map (fun y => (y + (8#64),8))) = _
    rw [v10at8]; rfl
  have ex9 := Observed.RISCV64.execute_addi (prepared c.base 17 m9) _ (.Regidx 0) (.Regidx 5) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 17 m9) = .ok 0#64 _ from rfl) (put5 _ _)
  rw [BitVec.zero_add] at ex9
  let m10 := advanceRegister c.base 17 m9 .x5 (0#64)
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=18) e .x5 (0#64) rfl (by decide) rfl ex9
  have ex10 := Observed.RISCV64.execute_addi (prepared c.base 18 m10) _ (.Regidx 0) (.Regidx 6) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 18 m10) = .ok 0#64 _ from rfl) (put6 _ _)
  rw [BitVec.zero_add] at ex10
  let m11 := advanceRegister c.base 18 m10 .x6 (0#64)
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=19) e .x6 (0#64) rfl (by decide) rfl ex10
  have ex11 := Observed.RISCV64.execute_addi (prepared c.base 19 m11) _ (.Regidx 0) (.Regidx 7) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 19 m11) = .ok 0#64 _ from rfl) (put7 _ _)
  rw [BitVec.zero_add] at ex11
  let m12 := advanceRegister c.base 19 m11 .x7 (0#64)
  obtain ⟨h11,l12⟩ := l11.writeReg (j:=20) e .x7 (0#64) rfl (by decide) rfl ex11
  refine ⟨m12,?_,?_⟩
  · exact h0.recorded rfl (h1.recorded rfl (h2.recorded rfl (obs3 (h4.recorded rfl (obs5 (h6.recorded rfl (h7.recorded rfl (obs8 (h9.recorded rfl (h10.recorded rfl (h11.recorded rfl (.done _))))))))))))
  refine ⟨l12,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact nextData mem
  all_goals simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,byte_other,store_other,redirected,proceeded,inv.r10,inv.r11,inv.r12,inv.r13,inv.r14,inv.r15,inv.r16,inv.r17,inv.r29,atStage,Outcome.code,show size c.q (j+1) = size c.q j+1 by simp [size,Nat.add_assoc],nextIndex]
  all_goals repeat' first | exact True.intro | apply And.intro | rfl

end Libp2p.MsTake.RISCV64
