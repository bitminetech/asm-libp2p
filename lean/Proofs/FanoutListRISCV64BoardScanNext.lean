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

theorem nextRun (e : Boundary c p s)
    (h : Frame c p s t 72 i j) (z : Data c p s t xs)
    : ∃ u, Segment c.base c.caller t (phase c i j nextPath) u ∧
      (Frame c p s u 2 (i+1) j) ∧ Data c p s u xs := by
  obtain ⟨l0,old10,old11,old12,old13,old14,old15⟩ := h
  have v14at0 : t.regs.get? .x14 = some (word i) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex0 := Observed.RISCV64.execute_addi (prepared c.base 72 t) _ (.Regidx 14) (.Regidx 14) 1 _
    (reg14 _ _ ((prepare_read (by decide)).trans v14at0)) (put14 _ _)
  let m1 := advanceRegister c.base 72 t .x14 ((word i) + 1#64)
  obtain ⟨edge0,l1⟩ := l0.writeReg (j:=73) e .x14 ((word i) + 1#64) rfl (by decide) rfl ex0
  have v10at1 : m1.regs.get? .x10 = some (peer c.table i) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex1 := Observed.RISCV64.execute_addi (prepared c.base 73 m1) _ (.Regidx 10) (.Regidx 10) 184 _
    (reg10 _ _ ((prepare_read (by decide)).trans v10at1)) (put10 _ _)
  let m2 := advanceRegister c.base 73 m1 .x10 ((peer c.table i) + 184#64)
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=74) e .x10 ((peer c.table i) + 184#64) rfl (by decide) rfl ex1
  have v12at2 : m2.regs.get? .x12 = some (c.count) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  let m3 := advanceRegister c.base 74 m2 .x16 (word c.q.stride)
  obtain ⟨edge2,l3⟩ := l2.load (j:=75) (ptr:=c.count) (a:=c.count + 8) (word:=word c.q.stride) e
    (.Regidx 12) (.Regidx 16) 8 .x16 (fun w => w) rfl (.stride) (e.aligned _ _ (.stride)) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans v12at2)) ((z.same (u:=m2) rfl).transfer e).2.1 put16 rfl (by decide) rfl
  have obs2 : Recorded c (event c.base 74 (some (c.count + 8,8))) m2 m3 := by
    apply edge2.recorded
    change event c.base 74 ((m2.regs.get? .x12).map (fun v => (v + (8#64),8))) = _
    rw [v12at2]; simp
  have v11at3 : m3.regs.get? .x11 = some (entry c.column c.q i) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have v16at3 : m3.regs.get? .x16 = some (word c.q.stride) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex3 := Observed.RISCV64.execute_add (prepared c.base 75 m3) _ (.Regidx 16) (.Regidx 11) (.Regidx 11) _ _
    (reg11 _ _ ((prepare_read (by decide)).trans v11at3)) (reg16 _ _ ((prepare_read (by decide)).trans v16at3)) (put11 _ _)
  let m4 := advanceRegister c.base 75 m3 .x11 ((entry c.column c.q i) + (word c.q.stride))
  obtain ⟨edge3,l4⟩ := l3.writeReg (j:=76) e .x11 ((entry c.column c.q i) + (word c.q.stride)) rfl (by decide) rfl ex3
  let m5 := redirect c.base 76 2 m4
  obtain ⟨edge4,l5⟩ := l4.taken (j:=2) e (jump76 e l4)
  refine ⟨m5,?_,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (obs2 (edge3.recorded rfl (edge4.recorded rfl (.done _)))))
  · refine ⟨l5,?_,?_,?_,?_,?_,?_⟩
    all_goals simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,Option.some.injEq,BitVec.add_zero,BitVec.zero_add,inc,peerNext,entry_next]
    all_goals first | rfl | simp [word,peer,entry,BitVec.add_assoc]
  · exact z.same rfl

end Libp2p.Candidates.RISCV64.OnBoard
