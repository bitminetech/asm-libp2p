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

theorem shiftRun (e : Boundary c p s)
    (h : AtOld c p s t 52 i j x (key 0 (c.q.score y))) (z : Data c p s t xs)
    (fit : j+1 < c.q.input.length) (found : xs[j]? = some y)
    (cmp : (key 0 (c.q.score y) < key (-1) (c.q.score x)))
    : ∃ u, Segment c.base c.caller t (phase c j y shiftPath) u ∧
      (AtPhase c p s u (.inner i j x)) ∧ Data c p s u (xs.set (j+1) y) := by
  obtain ⟨⟨l0,old10,old11,old12,old13⟩,⟨old14,old15,old16⟩,old5,old7,old17⟩ := h
  have v17at0 : t.regs.get? .x17 = some (key 0 (c.q.score y)) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,old5,old7,old17]
  have v16at0 : t.regs.get? .x16 = some (key (-1) (c.q.score x)) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,old5,old7,old17]
  have ex0 := branch52 e l0 v17at0 v16at0
  have dec0 : ¬(¬(key 0 (c.q.score y)) < (key (-1) (c.q.score x))) := by exact fun h => h cmp
  dsimp only at ex0
  rw [if_neg dec0] at ex0
  let m1 := proceed c.base 52 t
  obtain ⟨edge0,l1⟩ := l0.fall (j:=53) e rfl ex0
  have v5at1 : m1.regs.get? .x5 = some (cell c.list j) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,old5,old7,old17]
  let m2 := advanceRegister c.base 53 m1 .x28 (y.setWidth 64)
  obtain ⟨edge1,l2⟩ := l1.loadPeerAt (j:=54) (k:=j) (v:=y) e
    (.Regidx 5) (.Regidx 28) .x28 (fun w => w) rfl (by omega)
    (reg5 _ _ ((prepare_read (by decide)).trans v5at1)) (z.contents _ _ found) put28 rfl (by decide) rfl
  have obs1 : Recorded c (event c.base 53 (some (cell c.list j,4))) m1 m2 := by
    apply edge1.recorded
    change event c.base 53 ((m1.regs.get? .x5).map (fun v => (v + (0#64),4))) = _
    rw [v5at1]; simp
  have v14at2 : m2.regs.get? .x14 = some (word (j+1)) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,old5,old7,old17]
  have ex2 := KeepOutbound.RISCV64.execute_slli2 (prepared c.base 54 m2) _ _ (.Regidx 14) (.Regidx 29)
    (reg14 _ _ ((prepare_read (by decide)).trans v14at2)) (put29 _ _)
  let m3 := advanceRegister c.base 54 m2 .x29 ((word (j+1)) <<< (2 : Nat))
  obtain ⟨edge2,l3⟩ := l2.writeReg (j:=55) e .x29 ((word (j+1)) <<< (2 : Nat)) rfl (by decide) rfl ex2
  have v10at3 : m3.regs.get? .x10 = some (c.list) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,old5,old7,old17]
  have v29at3 : m3.regs.get? .x29 = some ((word (j+1)) <<< (2 : Nat)) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,old5,old7,old17]
  have ex3 := Observed.RISCV64.execute_add (prepared c.base 55 m3) _ (.Regidx 29) (.Regidx 10) (.Regidx 29) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans v10at3)) (reg29 _ _ ((prepare_read (by decide)).trans v29at3)) (put29 _ _)
  rw [cellAddr] at ex3
  let m4 := advanceRegister c.base 55 m3 .x29 (cell c.list (j+1))
  obtain ⟨edge3,l4⟩ := l3.writeReg (j:=56) e .x29 (cell c.list (j+1)) rfl (by decide) rfl ex3
  have v29at4 : m4.regs.get? .x29 = some (cell c.list (j+1)) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,old5,old7,old17]
  have v28at4 : m4.regs.get? .x28 = some (y.setWidth 64) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,old5,old7,old17]
  let m5 := storeAdvanced c p 56 m4 (j+1) y
  obtain ⟨edge4,l5⟩ := l4.store (j:=57) (k:=(j+1)) (v:=y) e (.Regidx 28) (.Regidx 29) rfl fit
    (reg29 _ _ ((prepare_read (by decide)).trans v29at4)) (reg28 _ _ ((prepare_read (by decide)).trans v28at4)) rfl
  have obs4 : Recorded c (event c.base 56 (some (cell c.list (j+1),4))) m4 m5 := by
    apply edge4.recorded
    change event c.base 56 ((m4.regs.get? .x29).map (fun v => (v + (0#64),4))) = _
    rw [v29at4]; simp
  have v7at5 : m5.regs.get? .x7 = some (word j) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,old5,old7,old17]
  have ex5 := Observed.RISCV64.execute_addi (prepared c.base 57 m5) _ (.Regidx 7) (.Regidx 14) 0 _
    (reg7 _ _ ((prepare_read (by decide)).trans v7at5)) (put14 _ _)
  let m6 := advanceRegister c.base 57 m5 .x14 ((word j) + 0#64)
  obtain ⟨edge5,l6⟩ := l5.writeReg (j:=58) e .x14 ((word j) + 0#64) rfl (by decide) rfl ex5
  let m7 := redirect c.base 58 27 m6
  obtain ⟨edge6,l7⟩ := l6.taken (j:=27) e (jump58 e l6)
  refine ⟨m7,?_,?_,?_⟩
  · exact edge0.recorded rfl (obs1 (edge2.recorded rfl (edge3.recorded rfl (obs4 (edge5.recorded rfl (edge6.recorded rfl (.done _)))))))
  · refine ⟨⟨l7,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
    all_goals simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,old5,old7,old17,AtPhase,AtOld,Carry,Common,AtNew,Option.some.injEq,BitVec.add_zero,BitVec.zero_add]
    all_goals first | exact (succWord i).symm | rfl | simp [word,BitVec.add_assoc,cellAddr,previous]
  · exact (Data.set e z fit y).same rfl

end Libp2p.SortScore.RISCV64
