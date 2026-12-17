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

theorem pickRun (e : Boundary c p s)
    (h : AtPhase c p s t (.outer i)) (z : Data c p s t xs)
    (fit : i < c.q.input.length) (found : xs[i]? = some x)
    (member : x ∈ c.q.input)
    : ∃ u, Segment c.base c.caller t (phase c i x pickPath) u ∧
      (AtNew c p s u i x) ∧ Data c p s u xs := by
  obtain ⟨l0,old10,old11,old12,old13⟩ := h
  have v13at0 : t.regs.get? .x13 = some (word i) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13]
  have v11at0 : t.regs.get? .x11 = some (word c.q.input.length) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13]
  have ex0 := branch2 e l0 v13at0 v11at0
  have dec0 : ¬(¬(word i) < (word c.q.input.length)) := by exact fun h => h (word_lt fit e.valid.capacity)
  dsimp only at ex0
  rw [if_neg dec0] at ex0
  let m1 := proceed c.base 2 t
  obtain ⟨edge0,l1⟩ := l0.fall (j:=3) e rfl ex0
  have v13at1 : m1.regs.get? .x13 = some (word i) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13]
  have ex1 := KeepOutbound.RISCV64.execute_slli2 (prepared c.base 3 m1) _ _ (.Regidx 13) (.Regidx 5)
    (reg13 _ _ ((prepare_read (by decide)).trans v13at1)) (put5 _ _)
  let m2 := advanceRegister c.base 3 m1 .x5 ((word i) <<< (2 : Nat))
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=4) e .x5 ((word i) <<< (2 : Nat)) rfl (by decide) rfl ex1
  have v10at2 : m2.regs.get? .x10 = some (c.list) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13]
  have v5at2 : m2.regs.get? .x5 = some ((word i) <<< (2 : Nat)) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13]
  have ex2 := Observed.RISCV64.execute_add (prepared c.base 4 m2) _ (.Regidx 5) (.Regidx 10) (.Regidx 5) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans v10at2)) (reg5 _ _ ((prepare_read (by decide)).trans v5at2)) (put5 _ _)
  rw [cellAddr] at ex2
  let m3 := advanceRegister c.base 4 m2 .x5 (cell c.list i)
  obtain ⟨edge2,l3⟩ := l2.writeReg (j:=5) e .x5 (cell c.list i) rfl (by decide) rfl ex2
  have v5at3 : m3.regs.get? .x5 = some (cell c.list i) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13]
  let m4 := advanceRegister c.base 5 m3 .x15 (x.setWidth 64)
  obtain ⟨edge3,l4⟩ := l3.loadPeerAt (j:=6) (k:=i) (v:=x) e
    (.Regidx 5) (.Regidx 15) .x15 (fun w => w) rfl (by omega)
    (reg5 _ _ ((prepare_read (by decide)).trans v5at3)) (z.contents _ _ found) put15 rfl (by decide) rfl
  have obs3 : Recorded c (event c.base 5 (some (cell c.list i,4))) m3 m4 := by
    apply edge3.recorded
    change event c.base 5 ((m3.regs.get? .x5).map (fun v => (v + (0#64),4))) = _
    rw [v5at3]; simp
  have ex4 := Observed.RISCV64.execute_addi (prepared c.base 6 m4) _ (.Regidx 0) (.Regidx 6) 184 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 6 m4) = .ok 0#64 _ from rfl) (put6 _ _)
  rw [BitVec.zero_add] at ex4
  let m5 := advanceRegister c.base 6 m4 .x6 (184#64)
  obtain ⟨edge4,l5⟩ := l4.writeReg (j:=7) e .x6 (184#64) rfl (by decide) rfl ex4
  have v15at5 : m5.regs.get? .x15 = some (x.setWidth 64) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13]
  have v6at5 : m5.regs.get? .x6 = some (184#64) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13]
  have ex5 := ShellSize.RISCV64.execute_multiply (prepared c.base 7 m5)
    (.Regidx 15) (.Regidx 6) (.Regidx 16) _ _ _ (reg15 _ _ ((prepare_read (by decide)).trans v15at5)) (reg6 _ _ ((prepare_read (by decide)).trans v6at5)) (put16 _ _)
  let m6 := advanceRegister c.base 7 m5 .x16 (x.setWidth 64 * 184#64)
  obtain ⟨edge5,l6⟩ := l5.writeReg (j:=8) e .x16 (x.setWidth 64 * 184#64) rfl (by decide) rfl ex5
  have v16at6 : m6.regs.get? .x16 = some (x.setWidth 64 * 184#64) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13]
  have v12at6 : m6.regs.get? .x12 = some (c.table) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13]
  have ex6 := Observed.RISCV64.execute_add (prepared c.base 8 m6) _ (.Regidx 12) (.Regidx 16) (.Regidx 16) _ _
    (reg16 _ _ ((prepare_read (by decide)).trans v16at6)) (reg12 _ _ ((prepare_read (by decide)).trans v12at6)) (put16 _ _)
  let m7 := advanceRegister c.base 8 m6 .x16 ((x.setWidth 64 * 184#64) + (c.table))
  obtain ⟨edge6,l7⟩ := l6.writeReg (j:=9) e .x16 ((x.setWidth 64 * 184#64) + (c.table)) rfl (by decide) rfl ex6
  have v16at7 : m7.regs.get? .x16 = some ((x.setWidth 64 * 184#64) + (c.table)) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13]
  let m8 := advanceRegister c.base 9 m7 .x16 (c.q.score x)
  obtain ⟨edge7,l8⟩ := l7.load (j:=10) (ptr:=(x.setWidth 64 * 184#64) + (c.table)) (a:=field c.table x) (word:=c.q.score x) e
    (.Regidx 16) (.Regidx 16) 160 .x16 (fun w => w) rfl (.inl ⟨rfl,.inr ⟨x,member,rfl⟩⟩) (scoreAligned e _) (fieldOffset _ _)
    (reg16 _ _ ((prepare_read (by decide)).trans v16at7)) (Data.score e (z.same (u:=m7) rfl) member) put16 rfl (by decide) rfl
  have obs7 : Recorded c (event c.base 9 (some (field c.table x,8))) m7 m8 := by
    apply edge7.recorded
    change event c.base 9 ((m7.regs.get? .x16).map (fun v => (v + (160#64),8))) = _
    rw [v16at7]; simp [show ∀ (a : Peer) (b : Word), a.setWidth 64 * 184#64 + b + 160#64 = field b a from fieldOffset]
  refine ⟨m8,?_,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (edge2.recorded rfl (obs3 (edge4.recorded rfl (edge5.recorded rfl (edge6.recorded rfl (obs7 (.done _))))))))
  · refine ⟨⟨l8,?_,?_,?_,?_⟩,?_,?_⟩
    all_goals simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,AtPhase,AtOld,Carry,Common,AtNew,Option.some.injEq,BitVec.add_zero,BitVec.zero_add]
    all_goals first | exact (succWord i).symm | rfl | simp [word,BitVec.add_assoc,cellAddr,previous]
  · exact z.same rfl

end Libp2p.SortScore.RISCV64
