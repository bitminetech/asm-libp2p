import Proofs.McPutRISCV64Wrap
import Proofs.McPutRISCV64Restore
noncomputable section
namespace Libp2p.McPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


def commitPath (c : Call) : List Observation := [event c.base 50 (some (c.state+1544,8)),
  event c.base 51 (some (c.state+1552,8)),
  event c.base 52,
  event c.base 53 (some (c.state+1552,8))]


theorem headChange (e : Boundary c p s) (h : Post c p s t) :
    let u := storeWord p t (c.state+1544) (word (nextHead c.q))
    Delta p c.edits (spills c p s) u ∧ loadWord p u (c.state+1552) = word (remaining c.q) := by
  have hd := e.valid.header
  refine ⟨Delta.word e h.delta (headWord c) (fun _ hj => .inl (stateByte e (i:=1544) (by omega) _ hj)) _,
    Eq.trans ?_ h.used⟩
  apply preserved e (headWord c) (fun _ g => .inr (.inl (statePart e (i:=1552) (by omega) g)))
  rintro _ ⟨⟨j,hj⟩,rfl⟩ ⟨⟨k,hk⟩,eq⟩
  bv_omega

theorem resultForm (c : Call) (p : Mapping) (s : Machine) :
    storeWord p (storeWord p (cleared c p s c.q.tx) (c.state+1544) (word (nextHead c.q)))
      (c.state+1552) (word (remaining c.q)+1) = result c p s := by
  have add : word (remaining c.q)+1 = word (remaining c.q+1) := by
    unfold word; rw [BitVec.ofNat_add]; rfl
  rw [add]
  simp only [result,reference,publish,cleared,filled,indexed,dropped,id]

theorem commitRun (e : Boundary c p s) (l : Live c p s t 50) (mem : t.mem = (cleared c p s c.q.tx).mem)
    (post : Post c p s t) (x2 : t.regs.get? .x2 = some c.frame) (x10 : t.regs.get? .x10 = some c.state)
    (x13 : t.regs.get? .x13 = some (word (nextHead c.q))) :
    ∃ u, SegmentAt c t (commitPath c) u ∧ Live c p s u 54 ∧ u.mem = (result c p s).mem ∧
      Delta p c.edits (spills c p s) u ∧ u.regs.get? .x2 = some c.frame := by
  let m50 := t
  have l50 := l
  have ptr50 : m50.regs.get? .x10 = some c.state := by
    simp (disch := decide) only [m50,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x13,BitVec.add_zero]
  have val50 : m50.regs.get? .x13 = some (word (nextHead c.q)) := by
    simp (disch := decide) only [m50,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x13,BitVec.add_zero]
  let m51 := storeAdvanced p c.base 50 m50 (c.state+1544) (word (nextHead c.q))
  obtain ⟨h50,l51⟩ := l50.store (j:=51) (word:=word (nextHead c.q)) (ptr:=c.state) (a:=c.state+1544) e
    (.Regidx 13) (.Regidx 10) 1544 rfl (headWord c) (alignWrite e (headWord c)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr50))
    (reg13 _ _ ((prepare_read (by decide)).trans val50)) rfl
  have r50 : Recorded c (event c.base 50 (some (c.state+1544,8))) m50 m51 := by
    apply h50.recorded
    change event c.base 50 ((m50.regs.get? .x10).map (fun y => (y + (1544#64),8))) = _
    rw [ptr50]; rfl
  have ptr51 : m51.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m51,m50,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x13,BitVec.add_zero]
  have ok51 : c.readable (c.state+1552) 8 := ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩
  have read51 : loadWord p m51 (c.state+1552) = word (remaining c.q) := by
    exact (headChange e post).2
  let m52 := advanceRegister c.base 51 m51 .x14 (word (remaining c.q))
  obtain ⟨h51,l52⟩ := l51.load (j:=52) (ptr:=(c.state)) (a:=c.state+1552) (word:=word (remaining c.q)) e
    (.Regidx 10) (.Regidx 14) 1552 .x14 id rfl ok51 (alignRead e ok51) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr51))
    read51 put14 rfl (by decide) rfl
  have r51 : Recorded c (event c.base 51 (some (c.state+1552,8))) m51 m52 := by
    apply h51.recorded
    change event c.base 51 ((m51.regs.get? .x10).map (fun y => (y + (1552#64),8))) = _
    rw [ptr51]; rfl
  have src52 : m52.regs.get? .x14 = some (word (remaining c.q)) := by
    simp (disch := decide) only [m52,m51,m50,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x13,BitVec.add_zero]
  have ex52 := Observed.RISCV64.execute_addi (prepared c.base 52 m52) _ (.Regidx 14) (.Regidx 14) 1 _
    (reg14 _ _ ((prepare_read (by decide)).trans src52)) (put14 _ _)
  let m53 := advanceRegister c.base 52 m52 .x14 (word (remaining c.q)+1)
  obtain ⟨h52,l53⟩ := l52.writeReg (j:=53) e .x14 (word (remaining c.q)+1) rfl (by decide) rfl ex52
  have r52 : Recorded c (event c.base 52) m52 m53 := h52.recorded rfl
  have ptr53 : m53.regs.get? .x10 = some c.state := by
    simp (disch := decide) only [m53,m52,m51,m50,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x13,BitVec.add_zero]
  have val53 : m53.regs.get? .x14 = some (word (remaining c.q)+1) := by
    simp (disch := decide) only [m53,m52,m51,m50,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x13,BitVec.add_zero]
  let m54 := storeAdvanced p c.base 53 m53 (c.state+1552) (word (remaining c.q)+1)
  obtain ⟨h53,l54⟩ := l53.store (j:=54) (word:=word (remaining c.q)+1) (ptr:=c.state) (a:=c.state+1552) e
    (.Regidx 14) (.Regidx 10) 1552 rfl (countWord c) (alignWrite e (countWord c)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr53))
    (reg14 _ _ ((prepare_read (by decide)).trans val53)) rfl
  have r53 : Recorded c (event c.base 53 (some (c.state+1552,8))) m53 m54 := by
    apply h53.recorded
    change event c.base 53 ((m53.regs.get? .x10).map (fun y => (y + (1552#64),8))) = _
    rw [ptr53]; rfl
  have dh : Delta p c.edits (spills c p s) m53 := (headChange e post).1.same rfl
  have hd := e.valid.header
  have du : Delta p c.edits (spills c p s) m54 := (Delta.word e dh (countWord c)
    (fun _ hj => .inl (stateByte e (i:=1552) (by omega) _ hj)) (word (remaining c.q)+1)).same rfl
  have m : m54.mem = (storeWord p (storeWord p (cleared c p s c.q.tx) (c.state+1544)
      (word (nextHead c.q))) (c.state+1552) (word (remaining c.q)+1)).mem :=
    storeEq (storeEq mem (c.state+1544) (word (nextHead c.q)) p) (c.state+1552) (word (remaining c.q)+1) p
  refine ⟨m54,r50 (r51 (r52 (r53 (.done _)))),l54,?_,du,?_⟩
  · exact m.trans (congrArg (fun x : Machine => x.mem) (resultForm c p s))
  · simp (disch := decide) only [m54,m53,m52,m51,m50,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x13,BitVec.add_zero]

end Libp2p.McPut.RISCV64
