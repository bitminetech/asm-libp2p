import Proofs.MeshAddRISCV64Compute
noncomputable section
namespace Libp2p.MeshAdd.RISCV64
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


def graftPC (b : Address) := b-7312
def enterGraft (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 31 s) .nextPC (graftPC base)) .x1
    (sequentialTarget base 31)) .PC (graftPC base)

theorem transferGraft (e : Boundary c p s) (l : Live c p s t 31) :
    Edge c 31 t (enterGraft c.base t) ∧ Stable p s (enterGraft c.base t) := by
  have prep : Stable p s (prepared c.base 31 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 31 t).regs.get? .PC = some (sitePC c.base 31) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 31 + (-7436#21).signExtend 64 = graftPC c.base := by
    change c.base + 124#64 + (-7436#21).signExtend 64 = c.base - 7312
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 31 + (-7436#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.targetEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 31 t) (sitePC c.base 31) (sequentialTarget c.base 31)
    (-7436#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkGraft (b : Address) : sequentialTarget b 31 = b+128 := by
  change b + 124#64 + 4#64 = b + 128#64
  rw [BitVec.add_assoc]; rfl

theorem enterGraft_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterGraft b s).regs.get? r = s.regs.get? r := by
  rw [enterGraft,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next




theorem transfer (e : Boundary c p s) (h : Ready c p s t) :
    ∃ u, Segment c.base c.caller t (update c) u ∧ Stable p s u ∧
      u.mem = (joined c p s).mem ∧ GSSendGraft.RISCV64.Boundary c.graft p u := by
  let m26 := t
  have l26 := h.live
  have ptr26 : m26.regs.get? .x15 = some (cell c.state c.q) := by
    simp (disch := decide) only [m26,store_other,enterGraft_other,h.x10,h.x11,h.x2,h.x12,h.x13,h.x14,h.x15,h.x16,h.x17,h.x5]
  have val26 : m26.regs.get? .x13 = some (c.q.membership ||| 2) := by
    simp (disch := decide) only [m26,store_other,enterGraft_other,h.x10,h.x11,h.x2,h.x12,h.x13,h.x14,h.x15,h.x16,h.x17,h.x5]
  have ok26 : c.writable (cell c.state c.q) := .inr (.inl rfl)
  let m27 := storeAdvanced p c.base 26 m26 (cell c.state c.q) (c.q.membership ||| 2)
  obtain ⟨h26,l27⟩ := l26.store (j:=27) (word:=c.q.membership ||| 2) (ptr:=cell c.state c.q) (a:=cell c.state c.q) e
    (.Regidx 13) (.Regidx 15) 0 rfl ok26 (e.aligned _ (.inr ⟨rfl,ok26⟩)) (BitVec.add_zero _)
    (reg15 _ _ ((prepare_read (by decide)).trans ptr26))
    (reg13 _ _ ((prepare_read (by decide)).trans val26)) rfl
  have r26 : Recorded c (event c.base 26 (some (cell c.state c.q,8))) m26 m27 := by
    apply h26.recorded
    change event c.base 26 ((m26.regs.get? .x15).map (fun y => (y + (0#64),8))) = _
    rw [ptr26]; simp
  have ptr27 : m27.regs.get? .x15 = some (cell c.state c.q) := by
    simp (disch := decide) only [m27,m26,store_other,enterGraft_other,h.x10,h.x11,h.x2,h.x12,h.x13,h.x14,h.x15,h.x16,h.x17,h.x5]
  have val27 : m27.regs.get? .x14 = some (c.q.now) := by
    simp (disch := decide) only [m27,m26,store_other,enterGraft_other,h.x10,h.x11,h.x2,h.x12,h.x13,h.x14,h.x15,h.x16,h.x17,h.x5]
  have ok27 : c.writable (cell c.state c.q+8) := .inr (.inr (.inl rfl))
  let m28 := storeAdvanced p c.base 27 m27 (cell c.state c.q+8) (c.q.now)
  obtain ⟨h27,l28⟩ := l27.store (j:=28) (word:=c.q.now) (ptr:=cell c.state c.q) (a:=cell c.state c.q+8) e
    (.Regidx 14) (.Regidx 15) 8 rfl ok27 (e.aligned _ (.inr ⟨rfl,ok27⟩)) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans ptr27))
    (reg14 _ _ ((prepare_read (by decide)).trans val27)) rfl
  have r27 : Recorded c (event c.base 27 (some (cell c.state c.q+8,8))) m27 m28 := by
    apply h27.recorded
    change event c.base 27 ((m27.regs.get? .x15).map (fun y => (y + (8#64),8))) = _
    rw [ptr27]; rfl
  have ptr28 : m28.regs.get? .x12 = some (topicSlot c.state c.q) := by
    simp (disch := decide) only [m28,m27,m26,store_other,enterGraft_other,h.x10,h.x11,h.x2,h.x12,h.x13,h.x14,h.x15,h.x16,h.x17,h.x5]
  have val28 : m28.regs.get? .x5 = some (c.q.mesh+1) := by
    simp (disch := decide) only [m28,m27,m26,store_other,enterGraft_other,h.x10,h.x11,h.x2,h.x12,h.x13,h.x14,h.x15,h.x16,h.x17,h.x5]
  have ok28 : c.writable (topicSlot c.state c.q+288) := .inr (.inr (.inr (.inl rfl)))
  let m29 := storeAdvanced p c.base 28 m28 (topicSlot c.state c.q+288) (c.q.mesh+1)
  obtain ⟨h28,l29⟩ := l28.store (j:=29) (word:=c.q.mesh+1) (ptr:=topicSlot c.state c.q) (a:=topicSlot c.state c.q+288) e
    (.Regidx 5) (.Regidx 12) 288 rfl ok28 (e.aligned _ (.inr ⟨rfl,ok28⟩)) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans ptr28))
    (reg5 _ _ ((prepare_read (by decide)).trans val28)) rfl
  have r28 : Recorded c (event c.base 28 (some (topicSlot c.state c.q+288,8))) m28 m29 := by
    apply h28.recorded
    change event c.base 28 ((m28.regs.get? .x12).map (fun y => (y + (288#64),8))) = _
    rw [ptr28]; rfl
  have ptr29 : m29.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m29,m28,m27,m26,store_other,enterGraft_other,h.x10,h.x11,h.x2,h.x12,h.x13,h.x14,h.x15,h.x16,h.x17,h.x5]
  have val29 : m29.regs.get? .x16 = some (peerOffset c.q) := by
    simp (disch := decide) only [m29,m28,m27,m26,store_other,enterGraft_other,h.x10,h.x11,h.x2,h.x12,h.x13,h.x14,h.x15,h.x16,h.x17,h.x5]
  have ok29 : c.writable (c.input+40) := .inr (.inr (.inr (.inr (.inl rfl))))
  let m30 := storeAdvanced p c.base 29 m29 (c.input+40) (peerOffset c.q)
  obtain ⟨h29,l30⟩ := l29.store (j:=30) (word:=peerOffset c.q) (ptr:=c.input) (a:=c.input+40) e
    (.Regidx 16) (.Regidx 11) 40 rfl ok29 (e.aligned _ (.inr ⟨rfl,ok29⟩)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr29))
    (reg16 _ _ ((prepare_read (by decide)).trans val29)) rfl
  have r29 : Recorded c (event c.base 29 (some (c.input+40,8))) m29 m30 := by
    apply h29.recorded
    change event c.base 29 ((m29.regs.get? .x11).map (fun y => (y + (40#64),8))) = _
    rw [ptr29]; rfl
  have ptr30 : m30.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,store_other,enterGraft_other,h.x10,h.x11,h.x2,h.x12,h.x13,h.x14,h.x15,h.x16,h.x17,h.x5]
  have val30 : m30.regs.get? .x17 = some (topicOffset c.q) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,store_other,enterGraft_other,h.x10,h.x11,h.x2,h.x12,h.x13,h.x14,h.x15,h.x16,h.x17,h.x5]
  have ok30 : c.writable (c.input+48) := .inr (.inr (.inr (.inr (.inr (rfl)))))
  let m31 := storeAdvanced p c.base 30 m30 (c.input+48) (topicOffset c.q)
  obtain ⟨h30,l31⟩ := l30.store (j:=31) (word:=topicOffset c.q) (ptr:=c.input) (a:=c.input+48) e
    (.Regidx 17) (.Regidx 11) 48 rfl ok30 (e.aligned _ (.inr ⟨rfl,ok30⟩)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr30))
    (reg17 _ _ ((prepare_read (by decide)).trans val30)) rfl
  have r30 : Recorded c (event c.base 30 (some (c.input+48,8))) m30 m31 := by
    apply h30.recorded
    change event c.base 30 ((m30.regs.get? .x11).map (fun y => (y + (48#64),8))) = _
    rw [ptr30]; rfl
  obtain ⟨edge,stable⟩ := transferGraft e l31
  have r31 : Recorded c (event c.base 31) m31 (enterGraft c.base m31) := edge.recorded rfl
  have mem : (enterGraft c.base m31).mem = (joined c p s).mem :=
    storeEq (storeEq (storeEq (storeEq (storeEq (h.mem) (cell c.state c.q) (c.q.membership ||| 2) p) (cell c.state c.q+8) (c.q.now) p) (topicSlot c.state c.q+288) (c.q.mesh+1) p) (c.input+40) (peerOffset c.q) p) (c.input+48) (topicOffset c.q) p
  refine ⟨_,r26 (r27 (r28 (r29 (r30 (r31 (.done _)))))),stable,mem,e.send _ stable (read_put _ _ _) ?_ ?_ ?_ ?_ mem⟩
  · rw [enterGraft,read_put_other _ _ _ _ (by decide),read_put,linkGraft]
  all_goals simp (disch := decide) only [m31,m30,m29,m28,m27,m26,store_other,enterGraft_other,h.x10,h.x11,h.x2,h.x12,h.x13,h.x14,h.x15,h.x16,h.x17,h.x5]

end Libp2p.MeshAdd.RISCV64
