import Proofs.SeenAddRISCV64Wrap
import Proofs.SeenAddRISCV64Restore
noncomputable section
namespace Libp2p.SeenAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


def commitPath (c : Call) : List Observation := [event c.base 55 (some (c.state+1528,8)),
  event c.base 56 (some (c.state+1536,8)),
  event c.base 57,
  event c.base 58 (some (c.state+1536,8))]


theorem headChange (e : Boundary c p s) (h : Post c p s t) :
    let u := storeWord p t (c.state+1528) (word (nextHead c.q))
    Delta p c.edits (spills c p s) u ∧ loadWord p u (c.state+1536) = word (remaining c.q) := by
  have hd := e.valid.header
  refine ⟨Delta.word e h.delta (headWord c) (fun _ hj => .inl (stateByte e (i:=1528) (by omega) _ hj)) _,
    Eq.trans ?_ h.used⟩
  apply preserved e (headWord c) (fun _ g => .inr (.inl (statePart e (i:=1536) (by omega) g)))
  rintro _ ⟨⟨j,hj⟩,rfl⟩ ⟨⟨k,hk⟩,eq⟩
  bv_omega

theorem direct {M : Type} (store : M → Word → Cell → M) (write : M → Word → Word → M)
    (a out : Word) (q : Request) (m : M) :
    publish write a q (fill write a q (write (addIndex store a q (evict store write a q m)) out (word q.head))) =
      reference store write id id a out q m := by
  simp only [reference,id,ite_self]

theorem resultForm (c : Call) (p : Mapping) (s : Machine) :
    storeWord p (storeWord p (filled c p s) (c.state+1528) (word (nextHead c.q)))
      (c.state+1536) (word (remaining c.q)+1) = result c p s := by
  have add : word (remaining c.q)+1 = word (remaining c.q+1) := by
    unfold word; rw [BitVec.ofNat_add]; rfl
  rw [add]
  exact direct (IdxDel.RISCV64.storeCell p) (storeWord p) c.state c.output c.q (spills c p s)

theorem commitRun (e : Boundary c p s) (l : Live c p s t 55) (mem : t.mem = (filled c p s).mem)
    (post : Post c p s t) (x2 : t.regs.get? .x2 = some c.frame) (x10 : t.regs.get? .x10 = some c.state)
    (x13 : t.regs.get? .x13 = some (word (nextHead c.q))) :
    ∃ u, SegmentAt c t (commitPath c) u ∧ Live c p s u 59 ∧ u.mem = (result c p s).mem ∧
      Delta p c.edits (spills c p s) u ∧ u.regs.get? .x2 = some c.frame := by
  let m55 := t
  have l55 := l
  have ptr55 : m55.regs.get? .x10 = some c.state := by
    simp (disch := decide) only [m55,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x13,BitVec.add_zero]
  have val55 : m55.regs.get? .x13 = some (word (nextHead c.q)) := by
    simp (disch := decide) only [m55,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x13,BitVec.add_zero]
  let m56 := storeAdvanced p c.base 55 m55 (c.state+1528) (word (nextHead c.q))
  obtain ⟨h55,l56⟩ := l55.store (j:=56) (word:=word (nextHead c.q)) (ptr:=c.state) (a:=c.state+1528) e
    (.Regidx 13) (.Regidx 10) 1528 rfl (headWord c) (alignWrite e (headWord c)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr55))
    (reg13 _ _ ((prepare_read (by decide)).trans val55)) rfl
  have r55 : Recorded c (event c.base 55 (some (c.state+1528,8))) m55 m56 := by
    apply h55.recorded
    change event c.base 55 ((m55.regs.get? .x10).map (fun y => (y + (1528#64),8))) = _
    rw [ptr55]; rfl
  have ptr56 : m56.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m56,m55,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x13,BitVec.add_zero]
  have ok56 : c.readable (c.state+1536) 8 := ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩
  have read56 : loadWord p m56 (c.state+1536) = word (remaining c.q) := by
    exact (headChange e post).2
  let m57 := advanceRegister c.base 56 m56 .x14 (word (remaining c.q))
  obtain ⟨h56,l57⟩ := l56.load (j:=57) (ptr:=(c.state)) (a:=c.state+1536) (word:=word (remaining c.q)) e
    (.Regidx 10) (.Regidx 14) 1536 .x14 id rfl ok56 (alignRead e ok56) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr56))
    read56 put14 rfl (by decide) rfl
  have r56 : Recorded c (event c.base 56 (some (c.state+1536,8))) m56 m57 := by
    apply h56.recorded
    change event c.base 56 ((m56.regs.get? .x10).map (fun y => (y + (1536#64),8))) = _
    rw [ptr56]; rfl
  have src57 : m57.regs.get? .x14 = some (word (remaining c.q)) := by
    simp (disch := decide) only [m57,m56,m55,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x13,BitVec.add_zero]
  have ex57 := Observed.RISCV64.execute_addi (prepared c.base 57 m57) _ (.Regidx 14) (.Regidx 14) 1 _
    (reg14 _ _ ((prepare_read (by decide)).trans src57)) (put14 _ _)
  let m58 := advanceRegister c.base 57 m57 .x14 (word (remaining c.q)+1)
  obtain ⟨h57,l58⟩ := l57.writeReg (j:=58) e .x14 (word (remaining c.q)+1) rfl (by decide) rfl ex57
  have r57 : Recorded c (event c.base 57) m57 m58 := h57.recorded rfl
  have ptr58 : m58.regs.get? .x10 = some c.state := by
    simp (disch := decide) only [m58,m57,m56,m55,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x13,BitVec.add_zero]
  have val58 : m58.regs.get? .x14 = some (word (remaining c.q)+1) := by
    simp (disch := decide) only [m58,m57,m56,m55,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x13,BitVec.add_zero]
  let m59 := storeAdvanced p c.base 58 m58 (c.state+1536) (word (remaining c.q)+1)
  obtain ⟨h58,l59⟩ := l58.store (j:=59) (word:=word (remaining c.q)+1) (ptr:=c.state) (a:=c.state+1536) e
    (.Regidx 14) (.Regidx 10) 1536 rfl (countWord c) (alignWrite e (countWord c)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr58))
    (reg14 _ _ ((prepare_read (by decide)).trans val58)) rfl
  have r58 : Recorded c (event c.base 58 (some (c.state+1536,8))) m58 m59 := by
    apply h58.recorded
    change event c.base 58 ((m58.regs.get? .x10).map (fun y => (y + (1536#64),8))) = _
    rw [ptr58]; rfl
  have dh : Delta p c.edits (spills c p s) m58 := (headChange e post).1.same rfl
  have hd := e.valid.header
  have du : Delta p c.edits (spills c p s) m59 := (Delta.word e dh (countWord c)
    (fun _ hj => .inl (stateByte e (i:=1536) (by omega) _ hj)) (word (remaining c.q)+1)).same rfl
  have m : m59.mem = (storeWord p (storeWord p (filled c p s) (c.state+1528)
      (word (nextHead c.q))) (c.state+1536) (word (remaining c.q)+1)).mem :=
    storeEq (storeEq mem (c.state+1528) (word (nextHead c.q)) p) (c.state+1536) (word (remaining c.q)+1) p
  refine ⟨m59,r55 (r56 (r57 (r58 (.done _)))),l59,?_,du,?_⟩
  · exact m.trans (congrArg (fun x : Machine => x.mem) (resultForm c p s))
  · simp (disch := decide) only [m59,m58,m57,m56,m55,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x13,BitVec.add_zero]

end Libp2p.SeenAdd.RISCV64
