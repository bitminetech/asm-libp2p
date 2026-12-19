import Proofs.FanoutListRISCV64BoardFlow
noncomputable section
namespace Libp2p.Candidates.RISCV64.OnBoard
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {xs : List Index} {k l : Nat} {v : Index}
open MuxRst.RISCV64 (patchU32 patchU32_outside)

variable {i j : Nat}

theorem emitRun (e : Boundary c p s)
    (h : Frame c p s t 68 i j) (z : Data c p s t xs)
    (len : xs.length = j) (fit : j < c.q.count) (index : i < c.q.count)
    : ∃ u, Segment c.base c.caller t (phase c i j emitPath) u ∧
      (Frame c p s u 72 i (j+1)) ∧ Data c p s u (xs ++ [BitVec.ofNat 32 i]) := by
  obtain ⟨l0,old10,old11,old12,old13,old14,old15⟩ := h
  have v15at0 : t.regs.get? .x15 = some (word j) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex0 := KeepOutbound.RISCV64.execute_slli2 (prepared c.base 68 t) _ _ (.Regidx 15) (.Regidx 6)
    (reg15 _ _ ((prepare_read (by decide)).trans v15at0)) (put6 _ _)
  let m1 := advanceRegister c.base 68 t .x6 ((word j) <<< (2 : Nat))
  obtain ⟨edge0,l1⟩ := l0.writeReg (j:=69) e .x6 ((word j) <<< (2 : Nat)) rfl (by decide) rfl ex0
  have v13at1 : m1.regs.get? .x13 = some (c.list) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have v6at1 : m1.regs.get? .x6 = some ((word j) <<< (2 : Nat)) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex1 := Observed.RISCV64.execute_add (prepared c.base 69 m1) _ (.Regidx 6) (.Regidx 13) (.Regidx 6) _ _
    (reg13 _ _ ((prepare_read (by decide)).trans v13at1)) (reg6 _ _ ((prepare_read (by decide)).trans v6at1)) (put6 _ _)
  rw [cellAddr] at ex1
  let m2 := advanceRegister c.base 69 m1 .x6 (cell c.list j)
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=70) e .x6 (cell c.list j) rfl (by decide) rfl ex1
  have v6at2 : m2.regs.get? .x6 = some (cell c.list j) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have v14at2 : m2.regs.get? .x14 = some (word i) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  let m3 := storeAdvanced c p 70 m2 j (BitVec.ofNat 32 i)
  have narrowed : m2.regs.get? .x14 = some ((BitVec.ofNat 32 i).setWidth 64) := by
    rw [narrow (Nat.lt_of_lt_of_le index e.valid.capacity)];exact v14at2
  obtain ⟨edge2,l3⟩ := l2.store (j:=71) (k:=j) (v:=BitVec.ofNat 32 i) e (.Regidx 14) (.Regidx 6) rfl fit
    (reg6 _ _ ((prepare_read (by decide)).trans v6at2)) (reg14 _ _ ((prepare_read (by decide)).trans narrowed)) rfl
  have obs2 : Recorded c (event c.base 70 (some (cell (c.list) j,4))) m2 m3 := by
    apply edge2.recorded
    change event c.base 70 ((m2.regs.get? .x6).map (fun v => (v + (0#64),4))) = _
    rw [v6at2]; simp
  have v15at3 : m3.regs.get? .x15 = some (word j) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex3 := Observed.RISCV64.execute_addi (prepared c.base 71 m3) _ (.Regidx 15) (.Regidx 15) 1 _
    (reg15 _ _ ((prepare_read (by decide)).trans v15at3)) (put15 _ _)
  let m4 := advanceRegister c.base 71 m3 .x15 ((word j) + 1#64)
  obtain ⟨edge3,l4⟩ := l3.writeReg (j:=72) e .x15 ((word j) + 1#64) rfl (by decide) rfl ex3
  refine ⟨m4,?_,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (obs2 (edge3.recorded rfl (.done _))))
  · refine ⟨l4,?_,?_,?_,?_,?_,?_⟩
    all_goals simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,Option.some.injEq,BitVec.add_zero,BitVec.zero_add,inc,peerNext,entry_next]
    all_goals first | rfl | simp [word,peer,entry,BitVec.add_assoc]
  · exact (Data.append e z len fit (BitVec.ofNat 32 i)).same rfl

end Libp2p.Candidates.RISCV64.OnBoard
