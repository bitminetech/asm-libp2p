import Proofs.OnAcceptedRISCV64Row
noncomputable section
namespace Libp2p.OnAccepted.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


def movePath (c : Call) : List Observation := [event c.base 31,
  event c.base 32 (some (c.request+24,8)),
  event c.base 33 (some (c.row+32,8)),
  event c.base 34 (some (c.request+32,8)),
  event c.base 35 (some (c.row+40,8)),
  event c.base 36 (some (c.request+40,8)),
  event c.base 37 (some (c.row+48,8)),
  event c.base 38 (some (c.request+48,8)),
  event c.base 39 (some (c.row+56,8))]


theorem moveAddress (e : Boundary c p s) (l : Live c p s t 31)
    (mem : t.mem = (allocated c p s).mem) (h : Delta p c.rest (spills c p s) t)
    (nz : offset c.q ≠ 0) (x2 : t.regs.get? .x2 = some (c.frame))
    (x10 : t.regs.get? .x10 = some (c.state))
    (x11 : t.regs.get? .x11 = some (c.request))
    (x12 : t.regs.get? .x12 = some (c.actions))
    (x13 : t.regs.get? .x13 = some (offset c.q))
    (x14 : t.regs.get? .x14 = some (word c.q.count))
    (x15 : t.regs.get? .x15 = some (c.dest))
    (x16 : t.regs.get? .x16 = some (word (room c.q)))
    (x17 : t.regs.get? .x17 = some (c.q.token)) :
    ∃ u, SegmentAt c t (movePath c) u ∧ Live c p s u 40 ∧ u.mem = (addressed c p s).mem ∧
      u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x5 = some (c.row) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x12 = some (c.actions) ∧
      u.regs.get? .x13 = some (offset c.q) ∧
      u.regs.get? .x14 = some (word c.q.count) ∧
      u.regs.get? .x15 = some (c.dest) ∧
      u.regs.get? .x16 = some (word (room c.q)) ∧
      u.regs.get? .x17 = some (c.q.token) := by
  let m31 := t
  have l31 := l
  have lhs31 : m31.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have rhs31 : m31.regs.get? .x13 = some (offset c.q) := by
    simp (disch := decide) only [m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have ex31 := Observed.RISCV64.execute_add (prepared c.base 31 m31) _ (.Regidx 13) (.Regidx 10) (.Regidx 5) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs31)) (reg13 _ _ ((prepare_read (by decide)).trans rhs31)) (put5 _ _)
  let m32 := advanceRegister c.base 31 m31 .x5 (c.row)
  obtain ⟨h31,l32⟩ := l31.writeReg (j:=32) e .x5 (c.row) rfl (by decide) rfl ex31
  have r31 : Recorded c (event c.base 31) m31 m32 := h31.recorded rfl
  have ptr32 : m32.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have ok32 : c.readable (c.request+24) 8 := ⟨rfl,.inr (.inr (.inl ⟨24,by decide,by decide,rfl⟩))⟩
  have read32 : loadWord p m32 (c.request+24) = c.q.addr0 := by
    exact (requestAt e (ownedChange e h) 24 (by decide)).trans e.inputs.addr0
  let m33 := advanceRegister c.base 32 m32 .x6 (c.q.addr0)
  obtain ⟨h32,l33⟩ := l32.load (j:=33) (ptr:=(c.request)) (a:=c.request+24) (word:=c.q.addr0) e
    (.Regidx 11) (.Regidx 6) 24 .x6 id rfl ok32 (alignRead e ok32) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr32))
    read32 put6 rfl (by decide) rfl
  have r32 : Recorded c (event c.base 32 (some (c.request+24,8))) m32 m33 := by
    apply h32.recorded
    change event c.base 32 ((m32.regs.get? .x11).map (fun y => (y + (24#64),8))) = _
    rw [ptr32]; rfl
  have ptr33 : m33.regs.get? .x5 = some c.row := by
    simp (disch := decide) only [m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have val33 : m33.regs.get? .x6 = some (c.q.addr0) := by
    simp (disch := decide) only [m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  let m34 := storeAdvanced p c.base 33 m33 (c.row+32) (c.q.addr0)
  obtain ⟨h33,l34⟩ := l33.store (j:=34) (word:=c.q.addr0) (ptr:=c.row) (a:=c.row+32) e
    (.Regidx 6) (.Regidx 5) 32 rfl (rowW e nz 32 (by decide) (by decide)) (alignWrite e (rowW e nz 32 (by decide) (by decide))) rfl
    (reg5 _ _ ((prepare_read (by decide)).trans ptr33))
    (reg6 _ _ ((prepare_read (by decide)).trans val33)) rfl
  have r33 : Recorded c (event c.base 33 (some (c.row+32,8))) m33 m34 := by
    apply h33.recorded
    change event c.base 33 ((m33.regs.get? .x5).map (fun y => (y + (32#64),8))) = _
    rw [ptr33]; rfl
  have d0 : Delta p c.rest (spills c p s) m34 := putRow e nz h 32 (by decide) (by decide) c.q.addr0
  have ptr34 : m34.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have ok34 : c.readable (c.request+32) 8 := ⟨rfl,.inr (.inr (.inl ⟨32,by decide,by decide,rfl⟩))⟩
  have read34 : loadWord p m34 (c.request+32) = c.q.addr1 := by
    exact (requestAt e (ownedChange e d0) 32 (by decide)).trans e.inputs.addr1
  let m35 := advanceRegister c.base 34 m34 .x6 (c.q.addr1)
  obtain ⟨h34,l35⟩ := l34.load (j:=35) (ptr:=(c.request)) (a:=c.request+32) (word:=c.q.addr1) e
    (.Regidx 11) (.Regidx 6) 32 .x6 id rfl ok34 (alignRead e ok34) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr34))
    read34 put6 rfl (by decide) rfl
  have r34 : Recorded c (event c.base 34 (some (c.request+32,8))) m34 m35 := by
    apply h34.recorded
    change event c.base 34 ((m34.regs.get? .x11).map (fun y => (y + (32#64),8))) = _
    rw [ptr34]; rfl
  have ptr35 : m35.regs.get? .x5 = some c.row := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have val35 : m35.regs.get? .x6 = some (c.q.addr1) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  let m36 := storeAdvanced p c.base 35 m35 (c.row+40) (c.q.addr1)
  obtain ⟨h35,l36⟩ := l35.store (j:=36) (word:=c.q.addr1) (ptr:=c.row) (a:=c.row+40) e
    (.Regidx 6) (.Regidx 5) 40 rfl (rowW e nz 40 (by decide) (by decide)) (alignWrite e (rowW e nz 40 (by decide) (by decide))) rfl
    (reg5 _ _ ((prepare_read (by decide)).trans ptr35))
    (reg6 _ _ ((prepare_read (by decide)).trans val35)) rfl
  have r35 : Recorded c (event c.base 35 (some (c.row+40,8))) m35 m36 := by
    apply h35.recorded
    change event c.base 35 ((m35.regs.get? .x5).map (fun y => (y + (40#64),8))) = _
    rw [ptr35]; rfl
  have d1 : Delta p c.rest (spills c p s) m36 := putRow e nz d0 40 (by decide) (by decide) c.q.addr1
  have ptr36 : m36.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m36,m35,m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have ok36 : c.readable (c.request+40) 8 := ⟨rfl,.inr (.inr (.inl ⟨40,by decide,by decide,rfl⟩))⟩
  have read36 : loadWord p m36 (c.request+40) = c.q.addr2 := by
    exact (requestAt e (ownedChange e d1) 40 (by decide)).trans e.inputs.addr2
  let m37 := advanceRegister c.base 36 m36 .x6 (c.q.addr2)
  obtain ⟨h36,l37⟩ := l36.load (j:=37) (ptr:=(c.request)) (a:=c.request+40) (word:=c.q.addr2) e
    (.Regidx 11) (.Regidx 6) 40 .x6 id rfl ok36 (alignRead e ok36) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr36))
    read36 put6 rfl (by decide) rfl
  have r36 : Recorded c (event c.base 36 (some (c.request+40,8))) m36 m37 := by
    apply h36.recorded
    change event c.base 36 ((m36.regs.get? .x11).map (fun y => (y + (40#64),8))) = _
    rw [ptr36]; rfl
  have ptr37 : m37.regs.get? .x5 = some c.row := by
    simp (disch := decide) only [m37,m36,m35,m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have val37 : m37.regs.get? .x6 = some (c.q.addr2) := by
    simp (disch := decide) only [m37,m36,m35,m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  let m38 := storeAdvanced p c.base 37 m37 (c.row+48) (c.q.addr2)
  obtain ⟨h37,l38⟩ := l37.store (j:=38) (word:=c.q.addr2) (ptr:=c.row) (a:=c.row+48) e
    (.Regidx 6) (.Regidx 5) 48 rfl (rowW e nz 48 (by decide) (by decide)) (alignWrite e (rowW e nz 48 (by decide) (by decide))) rfl
    (reg5 _ _ ((prepare_read (by decide)).trans ptr37))
    (reg6 _ _ ((prepare_read (by decide)).trans val37)) rfl
  have r37 : Recorded c (event c.base 37 (some (c.row+48,8))) m37 m38 := by
    apply h37.recorded
    change event c.base 37 ((m37.regs.get? .x5).map (fun y => (y + (48#64),8))) = _
    rw [ptr37]; rfl
  have d2 : Delta p c.rest (spills c p s) m38 := putRow e nz d1 48 (by decide) (by decide) c.q.addr2
  have ptr38 : m38.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m38,m37,m36,m35,m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have ok38 : c.readable (c.request+48) 8 := ⟨rfl,.inr (.inr (.inl ⟨48,by decide,by decide,rfl⟩))⟩
  have read38 : loadWord p m38 (c.request+48) = c.q.addr3 := by
    exact (requestAt e (ownedChange e d2) 48 (by decide)).trans e.inputs.addr3
  let m39 := advanceRegister c.base 38 m38 .x6 (c.q.addr3)
  obtain ⟨h38,l39⟩ := l38.load (j:=39) (ptr:=(c.request)) (a:=c.request+48) (word:=c.q.addr3) e
    (.Regidx 11) (.Regidx 6) 48 .x6 id rfl ok38 (alignRead e ok38) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr38))
    read38 put6 rfl (by decide) rfl
  have r38 : Recorded c (event c.base 38 (some (c.request+48,8))) m38 m39 := by
    apply h38.recorded
    change event c.base 38 ((m38.regs.get? .x11).map (fun y => (y + (48#64),8))) = _
    rw [ptr38]; rfl
  have ptr39 : m39.regs.get? .x5 = some c.row := by
    simp (disch := decide) only [m39,m38,m37,m36,m35,m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have val39 : m39.regs.get? .x6 = some (c.q.addr3) := by
    simp (disch := decide) only [m39,m38,m37,m36,m35,m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  let m40 := storeAdvanced p c.base 39 m39 (c.row+56) (c.q.addr3)
  obtain ⟨h39,l40⟩ := l39.store (j:=40) (word:=c.q.addr3) (ptr:=c.row) (a:=c.row+56) e
    (.Regidx 6) (.Regidx 5) 56 rfl (rowW e nz 56 (by decide) (by decide)) (alignWrite e (rowW e nz 56 (by decide) (by decide))) rfl
    (reg5 _ _ ((prepare_read (by decide)).trans ptr39))
    (reg6 _ _ ((prepare_read (by decide)).trans val39)) rfl
  have r39 : Recorded c (event c.base 39 (some (c.row+56,8))) m39 m40 := by
    apply h39.recorded
    change event c.base 39 ((m39.regs.get? .x5).map (fun y => (y + (56#64),8))) = _
    rw [ptr39]; rfl
  refine ⟨m40,r31 (r32 (r33 (r34 (r35 (r36 (r37 (r38 (r39 (.done _))))))))),l40,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (storeEq (storeEq (storeEq (storeEq mem (c.row+32) c.q.addr0 p) (c.row+40) c.q.addr1 p) (c.row+48) c.q.addr2 p) (c.row+56) c.q.addr3 p)
  all_goals simp (disch := decide) only [m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]

end Libp2p.OnAccepted.RISCV64
