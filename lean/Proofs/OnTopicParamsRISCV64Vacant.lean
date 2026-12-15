import Proofs.OnTopicParamsRISCV64Ready
noncomputable section
namespace Libp2p.OnTopicParams.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem vacant (e : Boundary c p s) {i : Nat} (d : Cursor c p s t i 6)
    (hi : i < c.q.entries.length) (value : loadWord p s (c.row i) = 0) :
    ∃ u, Segment c.base c.caller t [event c.base 6,event c.base 7 (some (c.row i,8)),event c.base 8] u ∧ Cursor c p s u i 12 := by
  have test6 : word i ≠ word c.q.entries.length :=
    mt (TopicFind.eq_word (Nat.le_trans (Nat.le_of_lt hi) e.scan.valid.limit) e.scan.valid.limit).mp (Nat.ne_of_lt hi)
  let flag : Word := 0
  have flagAt : mappedBytes (p.view t) (c.row i) 8 = flag :=
    (congrFun (sameRead p d.mem) _).trans value
  have test8 : flag = 0 := by decide
  let t0 := t
  have l0 := d.live
  have ex6 := branch6 e l0 d.idx d.len
  dsimp only at ex6
  erw [if_neg test6] at ex6
  let t1 := proceed c.base 6 t0
  obtain ⟨h6,l1⟩ := l0.fall (j:=7) e rfl ex6
  have edge6 : Recorded c (event c.base 6) t0 t1 := h6.recorded rfl
  have r13at1 : t1.regs.get? .x13 = some (c.row i) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact d.ptr
  have ok7 : c.readable (c.row i) 8 := ⟨rfl,.inl ⟨i,hi,.inl rfl⟩⟩
  let t2 := advanceRegister c.base 7 t1 .x5 (flag)
  obtain ⟨h7,l2⟩ := l1.load (j:=8) (ptr:=c.row i) (a:=c.row i) (word:=flag) e
    (.Regidx 13) (.Regidx 5) 0 .x5 id rfl ok7 (e.alignedRead _ ok7) (BitVec.add_zero _)
    (reg13 _ _ ((prepare_read (by decide)).trans r13at1)) flagAt put5 rfl (by decide) rfl
  have edge7 : Recorded c (event c.base 7 (some (c.row i,8))) t1 t2 := by
    apply h7.recorded
    change event c.base 7 ((t1.regs.get? .x13).map (fun x => (x + (0#64),8))) = _
    rw [r13at1];simp only [Option.map_some,BitVec.add_zero]
  have r5at2 : t2.regs.get? .x5 = some (flag) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ex8 := branch8 e l2 r5at2
  dsimp only at ex8
  erw [if_pos test8] at ex8
  let t3 := redirect c.base 8 12 t2
  obtain ⟨h8,l3⟩ := l2.taken (j:=12) e ex8
  have edge8 : Recorded c (event c.base 8) t2 t3 := h8.recorded rfl
  have r13at3 : t3.regs.get? .x13 = some (c.row i) := by
    simp (disch := decide) only [t3,t2,advance_other,proceeded,redirected,store_other]
    exact r13at1
  have r14at3 : t3.regs.get? .x14 = some (word c.q.entries.length) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact d.len
  have r16at3 : t3.regs.get? .x16 = some (c.key+8) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact d.src
  have r12at3 : t3.regs.get? .x12 = some (c.out) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact d.out
  have r17at3 : t3.regs.get? .x17 = some (word i) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact d.idx
  exact ⟨_,edge6 (edge7 (edge8 (.done _))),l3,d.mem,r13at3,r14at3,r16at3,r12at3,r17at3⟩

end Libp2p.OnTopicParams.RISCV64
