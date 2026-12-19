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

theorem thresholdRun (e : Boundary c p s)
    (h : Frame c p s t 50 i j ∧ t.regs.get? .x16 = some (key (-1) (c.q.rows i).score)) (z : Data c p s t xs)
    : ∃ u, Segment c.base c.caller t (phase c i j thresholdPath) u ∧
      (Frame c p s u 51 i j ∧ u.regs.get? .x16 = some (key (-1) (c.q.rows i).score) ∧ u.regs.get? .x17 = some (c.q.floor)) ∧ Data c p s u xs := by
  obtain ⟨⟨l0,old10,old11,old12,old13,old14,old15⟩,old16⟩ := h
  have v12at0 : t.regs.get? .x12 = some (c.count) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  let m1 := advanceRegister c.base 50 t .x17 (c.q.floor)
  obtain ⟨edge0,l1⟩ := l0.load (j:=51) (ptr:=c.count) (a:=c.count + 32) (word:=c.q.floor) e
    (.Regidx 12) (.Regidx 17) 32 .x17 (fun w => w) rfl (.floor) (e.aligned _ _ (.floor)) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans v12at0)) ((z.same (u:=t) rfl).transfer e).2.2.2.2.1 put17 rfl (by decide) rfl
  have obs0 : Recorded c (event c.base 50 (some (c.count + 32,8))) t m1 := by
    apply edge0.recorded
    change event c.base 50 ((t.regs.get? .x12).map (fun v => (v + (32#64),8))) = _
    rw [v12at0]; simp
  refine ⟨m1,?_,?_,?_⟩
  · exact obs0 (.done _)
  · refine ⟨⟨l1,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
    all_goals simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,Option.some.injEq,BitVec.add_zero,BitVec.zero_add,inc,peerNext,entry_next]
    all_goals first | rfl | simp [word,peer,entry,BitVec.add_assoc]
  · exact z.same rfl

end Libp2p.Candidates.RISCV64.OnBoard
