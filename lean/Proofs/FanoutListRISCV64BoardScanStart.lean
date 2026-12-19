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

theorem startRun (e : Boundary c p s)
    : ∃ u, Segment c.base c.caller s (phase c 0 0 startPath) u ∧
      (Frame c p s u 2 0 0) ∧ Data c p s u [] := by
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have ex0 := Observed.RISCV64.execute_addi (prepared c.base 0 s) _ (.Regidx 0) (.Regidx 14) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 0 s) = .ok 0#64 _ from rfl) (put14 _ _)
  rw [BitVec.zero_add] at ex0
  let m1 := advanceRegister c.base 0 s .x14 (0#64)
  obtain ⟨edge0,l1⟩ := l0.writeReg (j:=1) e .x14 (0#64) rfl (by decide) rfl ex0
  have ex1 := Observed.RISCV64.execute_addi (prepared c.base 1 m1) _ (.Regidx 0) (.Regidx 15) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 1 m1) = .ok 0#64 _ from rfl) (put15 _ _)
  rw [BitVec.zero_add] at ex1
  let m2 := advanceRegister c.base 1 m1 .x15 (0#64)
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=2) e .x15 (0#64) rfl (by decide) rfl ex1
  refine ⟨m2,?_,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (.done _))
  · refine ⟨l2,?_,?_,?_,?_,?_,?_⟩
    all_goals simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,e.listPtr,e.countPtr,e.tablePtr,e.columnPtr,Option.some.injEq,BitVec.add_zero,BitVec.zero_add,inc,peerNext,entry_next]
    all_goals first | rfl | simp [word,peer,entry,BitVec.add_assoc]
  · refine ⟨Delta.refl _ _ _,?_,Nat.zero_le _⟩;intro k x h;simp at h

end Libp2p.Candidates.RISCV64.OnBoard
