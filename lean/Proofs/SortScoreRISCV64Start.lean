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

theorem startRun (e : Boundary c p s)
    : ∃ u, Segment c.base c.caller s (phase c 0 0 startPath) u ∧
      (AtPhase c p s u (.outer 1)) ∧ Data c p s u c.q.input := by
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have v11at0 : s.regs.get? .x11 = some (c.count) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,e.listPtr,e.countPtr,e.tablePtr]
  let m1 := advanceRegister c.base 0 s .x11 (word c.q.input.length)
  obtain ⟨edge0,l1⟩ := l0.load (j:=1) (ptr:=c.count) (a:=c.count) (word:=word c.q.input.length) e
    (.Regidx 11) (.Regidx 11) 0 .x11 (fun w => w) rfl (.inl ⟨rfl,.inl rfl⟩) e.countAligned (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans v11at0)) e.count put11 rfl (by decide) rfl
  have obs0 : Recorded c (event c.base 0 (some (c.count,8))) s m1 := by
    apply edge0.recorded
    change event c.base 0 ((s.regs.get? .x11).map (fun v => (v + (0#64),8))) = _
    rw [v11at0]; simp
  have ex1 := Observed.RISCV64.execute_addi (prepared c.base 1 m1) _ (.Regidx 0) (.Regidx 13) 1 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 1 m1) = .ok 0#64 _ from rfl) (put13 _ _)
  rw [BitVec.zero_add] at ex1
  let m2 := advanceRegister c.base 1 m1 .x13 (1#64)
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=2) e .x13 (1#64) rfl (by decide) rfl ex1
  refine ⟨m2,?_,?_,?_⟩
  · exact obs0 (edge1.recorded rfl (.done _))
  · refine ⟨l2,?_,?_,?_,?_⟩
    all_goals simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,e.listPtr,e.countPtr,e.tablePtr,AtPhase,AtOld,Carry,Common,AtNew,Option.some.injEq,BitVec.add_zero,BitVec.zero_add]
    all_goals first | exact (succWord i).symm | rfl | simp [word,BitVec.add_assoc,cellAddr,previous]
  · exact ⟨Delta.refl _ _ _,e.contents,rfl⟩

end Libp2p.SortScore.RISCV64
