import Proofs.WakeAtRISCV64RAM
import Proofs.ShellPollSetRISCV64Boundary
import Proofs.QEventRISCV64Support
import Proofs.QEventRISCV64Steps
import Proofs.CandidatesRISCV64Scan
noncomputable section
namespace Libp2p.Candidates.RISCV64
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

theorem Stable.patch {p : Mapping} {s t : Machine} (h : Stable p s t) (a v : Address)
    (ordinary : ∀ i < 8, p.ordinary (a + BitVec.ofNat 64 i)) :
    Stable p s (patchWord t a v) := by
  unfold patchWord
  generalize hx : List.range 8 = indices
  have valid : ∀ i ∈ indices, i < 8 := by rw [← hx]; simp
  clear hx
  induction indices generalizing t with
  | nil => exact h
  | cons i rest ih =>
    apply ih
    · exact ⟨h.registers, h.tags, h.effects, h.cycles, h.choices,
        h.ordinary.trans (RAMFrame.insert (ordinary i (valid i (by simp))) _)⟩
    · intro j member
      exact valid j (by simp [member])

theorem wordOwned (e : Boundary c p s) (n : Nat) (hn : n < 8) :
    c.owned (address c.count n) := by
  have h := e.countValid
  have v : c.result.Valid := by
    unfold Call.countMem Region.Valid at h
    unfold Call.result Region.Valid
    dsimp only at h ⊢
    omega
  exact .inr (region_contains_offset _ v n hn)

theorem ordinaryWord (e : Boundary c p s) :
    ∀ n < 8, p.ordinary (p.physical c.count + BitVec.ofNat 64 n) := by
  intro n hn
  exact (congrArg p.ordinary (e.resultContiguous n hn)).mp (e.ordinary _ (wordOwned e n hn))

theorem finalData (e : Boundary c p s) (z : Data c p s t xs) (j : Nat) :
    let m := patchWord t (p.physical c.count) (word j)
    Delta p c.owned s m ∧ Contents (loadPeer p m) c.list xs ∧
    loadWord p m c.count = word j := by
  refine ⟨?_,?_,mapped_saved_word p t c.count (word j) e.resultContiguous⟩
  · intro a ha
    refine (ShellPollSet.RISCV64.patchWord_outside t (p.physical c.count) (word j) a ?_).trans
      (z.safe _ (fun x h => ha x (.inl h)))
    exact fun n hn eq => ha _ (wordOwned e n hn) (eq.trans (e.resultContiguous n hn).symm)
  · intro l w hl
    have fit : l < c.q.count := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hl).choose z.length
    refine Eq.trans ?_ (z.contents _ _ hl)
    apply mapped_equal
    intro n hn
    change ((patchWord t (p.physical c.count) (word j)).mem[(p.physical (cell c.list l + word n)).toNat]?).getD 0 = _
    rw [ShellPollSet.RISCV64.patchWord_outside]
    · rfl
    intro b hb eq
    exact e.listApart c.count 8 .count b hb _ (listCell e fit n hn) ((e.resultContiguous b hb).trans eq.symm)

theorem doneRun (e : Boundary c p s)
    (h : Frame c p s t 77 i j) (z : Data c p s t xs) :
    ∃ u, Segment c.base c.caller t (phase c i j finishPath) u ∧
      (Stable p s u ∧ u.regs.get? .PC = some c.caller ∧ u.regs.get? .x10 = some 0#64) ∧
      Delta p c.owned s u ∧ Contents (loadPeer p u) c.list xs ∧ loadWord p u c.count = word j := by
  obtain ⟨l0,_,_,old12,_,_,old15⟩ := h
  have pre : Stable p s (prepared c.base 77 t) := l0.stable.put .nextPC _ rfl
  have grant := QEvent.RISCV64.output_vmem (value := word j) 0#12
    (show c.count + sign_extend (m := 64) 0#12 = c.count from BitVec.add_zero _)
    (e.resultWrite _ pre) e.countAligned (reg12 _ _ ((prepare_read (by decide)).trans old12))
  have effect := QEvent.RISCV64.execute_store_value _ _ (word j) (.Regidx 15) (.Regidx 12) 0#12
    (reg15 _ _ ((prepare_read (by decide)).trans old15)) grant
  have next : (patchWord (prepared c.base 77 t) (p.physical c.count) (word j)).regs.get? .nextPC =
      some (sequentialTarget c.base 77) := read_put _ _ _
  let m1 := put (patchWord (prepared c.base 77 t) (p.physical c.count) (word j)) .PC (sequentialTarget c.base 77)
  have edge0 : Edge c 77 t m1 := l0.step e effect next
  have obs : Recorded c (event c.base 77 (some (c.count,8))) t m1 := by
    apply edge0.recorded
    change event c.base 77 ((t.regs.get? .x12).map (fun v => (v + (0#64),8))) = _
    rw [old12]; simp
  obtain ⟨d,contents,count⟩ := finalData e z j
  have l1 : Live c p s m1 78 := by
    refine ⟨(pre.patch _ _ (ordinaryWord e)).put .PC _ rfl,?_,?_⟩
    · exact keepImage e d (fun _ a => a)
    · exact (read_put _ _ _).trans (congrArg some (pc_next _ 77 78 rfl))
  have ex1 := Observed.RISCV64.execute_addi (prepared c.base 78 m1) _ (.Regidx 0) (.Regidx 10) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 78 m1) = .ok 0#64 _ from rfl) (put10 _ _)
  rw [BitVec.zero_add] at ex1
  let m2 := advanceRegister c.base 78 m1 .x10 (0#64)
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=79) e .x10 (0#64) rfl (by decide) rfl ex1
  have link := (l2.stable.registers .x1 rfl).trans e.returnPtr
  have prep : Stable p s (prepared c.base 79 m2) := l2.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 79 m2) c.caller (sequentialTarget c.base 79)
    (by rw [prepare_read (by decide)]; exact link) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  let m3 := returns c.base c.caller m2
  have edge2 : Edge c 79 m2 m3 := l2.step e ret (read_put _ _ _)
  refine ⟨m3,?_,?_,?_⟩
  · exact obs (edge1.recorded rfl (edge2.recorded rfl (.done _)))
  · refine ⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_⟩
    exact (read_put_other _ _ _ _ (by decide : Register.x10 ≠ .PC)).trans
      ((read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)).trans
      ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  · exact ⟨d,contents,count⟩

end Libp2p.Candidates.RISCV64
