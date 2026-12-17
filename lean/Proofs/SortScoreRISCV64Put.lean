import Proofs.SortScoreRISCV64Flow
noncomputable section
namespace Libp2p.SortScore.RISCV64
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

variable {xs : List Peer} {k l : Nat} {v : Peer}
open MuxRst.RISCV64 (patchU32 patchU32_outside)

variable {i j : Nat} {x y : Peer}

theorem putRun (e : Boundary c p s)
    (h : AtPhase c p s t (.place i j x)) (z : Data c p s t xs)
    (fit : j < c.q.input.length)
    : ∃ u, Segment c.base c.caller t (phase c j 0 putPath) u ∧
      (AtPhase c p s u (.outer (i+1))) ∧ Data c p s u (xs.set j x) := by
  obtain ⟨⟨l0,old10,old11,old12,old13⟩,⟨old14,old15,old16⟩⟩ := h
  have v14at0 : t.regs.get? .x14 = some (word j) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have ex0 := KeepOutbound.RISCV64.execute_slli2 (prepared c.base 59 t) _ _ (.Regidx 14) (.Regidx 29)
    (reg14 _ _ ((prepare_read (by decide)).trans v14at0)) (put29 _ _)
  let m1 := advanceRegister c.base 59 t .x29 ((word j) <<< (2 : Nat))
  obtain ⟨edge0,l1⟩ := l0.writeReg (j:=60) e .x29 ((word j) <<< (2 : Nat)) rfl (by decide) rfl ex0
  have v10at1 : m1.regs.get? .x10 = some (c.list) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have v29at1 : m1.regs.get? .x29 = some ((word j) <<< (2 : Nat)) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have ex1 := Observed.RISCV64.execute_add (prepared c.base 60 m1) _ (.Regidx 29) (.Regidx 10) (.Regidx 29) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans v10at1)) (reg29 _ _ ((prepare_read (by decide)).trans v29at1)) (put29 _ _)
  rw [cellAddr] at ex1
  let m2 := advanceRegister c.base 60 m1 .x29 (cell c.list j)
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=61) e .x29 (cell c.list j) rfl (by decide) rfl ex1
  have v29at2 : m2.regs.get? .x29 = some (cell c.list j) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have v15at2 : m2.regs.get? .x15 = some (x.setWidth 64) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  let m3 := storeAdvanced c p 61 m2 j x
  obtain ⟨edge2,l3⟩ := l2.store (j:=62) (k:=j) (v:=x) e (.Regidx 15) (.Regidx 29) rfl fit
    (reg29 _ _ ((prepare_read (by decide)).trans v29at2)) (reg15 _ _ ((prepare_read (by decide)).trans v15at2)) rfl
  have obs2 : Recorded c (event c.base 61 (some (cell c.list j,4))) m2 m3 := by
    apply edge2.recorded
    change event c.base 61 ((m2.regs.get? .x29).map (fun v => (v + (0#64),4))) = _
    rw [v29at2]; simp
  have v13at3 : m3.regs.get? .x13 = some (word i) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have ex3 := Observed.RISCV64.execute_addi (prepared c.base 62 m3) _ (.Regidx 13) (.Regidx 13) 1 _
    (reg13 _ _ ((prepare_read (by decide)).trans v13at3)) (put13 _ _)
  let m4 := advanceRegister c.base 62 m3 .x13 ((word i) + 1#64)
  obtain ⟨edge3,l4⟩ := l3.writeReg (j:=63) e .x13 ((word i) + 1#64) rfl (by decide) rfl ex3
  let m5 := redirect c.base 63 2 m4
  obtain ⟨edge4,l5⟩ := l4.taken (j:=2) e (jump63 e l4)
  refine ⟨m5,?_,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (obs2 (edge3.recorded rfl (edge4.recorded rfl (.done _)))))
  · refine ⟨l5,?_,?_,?_,?_⟩
    all_goals simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,AtPhase,AtOld,Carry,Common,AtNew,Option.some.injEq,BitVec.add_zero,BitVec.zero_add]
    all_goals first | exact (succWord i).symm | rfl | simp [word,BitVec.add_assoc,cellAddr,previous]
  · exact (Data.set e z fit x).same rfl

end Libp2p.SortScore.RISCV64
