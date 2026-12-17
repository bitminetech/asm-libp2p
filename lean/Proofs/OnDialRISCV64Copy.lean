import Proofs.OnDialRISCV64Fields
noncomputable section
namespace Libp2p.OnDial.RISCV64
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



theorem moveAddress (e : Boundary c p s) (l : Live c p s t 36)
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
    ∃ u, SegmentAt c t (copyPath c) u ∧ Live c p s u 48 ∧ u.mem = (addressed c p s).mem ∧
      u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x5 = some (c.row) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x11 = some (c.request) ∧
      u.regs.get? .x12 = some (c.actions) ∧
      u.regs.get? .x13 = some (offset c.q) ∧
      u.regs.get? .x14 = some (word c.q.count) ∧
      u.regs.get? .x15 = some (c.dest) ∧
      u.regs.get? .x16 = some (word (room c.q)) ∧
      u.regs.get? .x17 = some (word c.q.idLen) := by
  let m36 := t
  have l36 := l
  have lhs36 : m36.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have rhs36 : m36.regs.get? .x13 = some (offset c.q) := by
    simp (disch := decide) only [m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have ex36 := Observed.RISCV64.execute_add (prepared c.base 36 m36) _ (.Regidx 13) (.Regidx 10) (.Regidx 5) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs36)) (reg13 _ _ ((prepare_read (by decide)).trans rhs36)) (put5 _ _)
  let m37 := advanceRegister c.base 36 m36 .x5 (c.row)
  obtain ⟨h36,l37⟩ := l36.writeReg (j:=37) e .x5 (c.row) rfl (by decide) rfl ex36
  have r36 : Recorded c (event c.base 36) m36 m37 := h36.recorded rfl
  have ptr37 : m37.regs.get? .x5 = some c.row := by
    simp (disch := decide) only [m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have val37 : m37.regs.get? .x17 = some (c.q.token) := by
    simp (disch := decide) only [m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  let m38 := storeAdvanced p c.base 37 m37 (c.row+24) (c.q.token)
  obtain ⟨h37,l38⟩ := l37.store (j:=38) (word:=c.q.token) (ptr:=c.row) (a:=c.row+24) e
    (.Regidx 17) (.Regidx 5) 24 rfl (rowW e nz 24 (by decide) (by decide)) (alignWrite e (rowW e nz 24 (by decide) (by decide))) rfl
    (reg5 _ _ ((prepare_read (by decide)).trans ptr37))
    (reg17 _ _ ((prepare_read (by decide)).trans val37)) rfl
  have r37 : Recorded c (event c.base 37 (some (c.row+24,8))) m37 m38 := by
    apply h37.recorded
    change event c.base 37 ((m37.regs.get? .x5).map (fun y => (y + (24#64),8))) = _
    rw [ptr37]; rfl
  have d37 : Delta p c.rest (spills c p s) m38 := putRow e nz h 24 (by decide) (by decide) (c.q.token)
  have ptr38 : m38.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have ok38 : c.readable (c.request+24) 8 := ⟨rfl,.inr (.inr (.inl ⟨24,by decide,by decide,rfl⟩))⟩
  have read38 : loadWord p m38 (c.request+24) = c.q.addr0 := by
    exact (requestAt e (ownedChange e d37) 24 (by decide)).trans e.inputs.addr0
  let m39 := advanceRegister c.base 38 m38 .x6 (c.q.addr0)
  obtain ⟨h38,l39⟩ := l38.load (j:=39) (ptr:=(c.request)) (a:=c.request+24) (word:=c.q.addr0) e
    (.Regidx 11) (.Regidx 6) 24 .x6 id rfl ok38 (alignRead e ok38) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr38))
    read38 put6 rfl (by decide) rfl
  have r38 : Recorded c (event c.base 38 (some (c.request+24,8))) m38 m39 := by
    apply h38.recorded
    change event c.base 38 ((m38.regs.get? .x11).map (fun y => (y + (24#64),8))) = _
    rw [ptr38]; rfl
  have ptr39 : m39.regs.get? .x5 = some c.row := by
    simp (disch := decide) only [m39,m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have val39 : m39.regs.get? .x6 = some (c.q.addr0) := by
    simp (disch := decide) only [m39,m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  let m40 := storeAdvanced p c.base 39 m39 (c.row+32) (c.q.addr0)
  obtain ⟨h39,l40⟩ := l39.store (j:=40) (word:=c.q.addr0) (ptr:=c.row) (a:=c.row+32) e
    (.Regidx 6) (.Regidx 5) 32 rfl (rowW e nz 32 (by decide) (by decide)) (alignWrite e (rowW e nz 32 (by decide) (by decide))) rfl
    (reg5 _ _ ((prepare_read (by decide)).trans ptr39))
    (reg6 _ _ ((prepare_read (by decide)).trans val39)) rfl
  have r39 : Recorded c (event c.base 39 (some (c.row+32,8))) m39 m40 := by
    apply h39.recorded
    change event c.base 39 ((m39.regs.get? .x5).map (fun y => (y + (32#64),8))) = _
    rw [ptr39]; rfl
  have d39 : Delta p c.rest (spills c p s) m40 := putRow e nz d37 32 (by decide) (by decide) (c.q.addr0)
  have ptr40 : m40.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m40,m39,m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have ok40 : c.readable (c.request+32) 8 := ⟨rfl,.inr (.inr (.inl ⟨32,by decide,by decide,rfl⟩))⟩
  have read40 : loadWord p m40 (c.request+32) = c.q.addr1 := by
    exact (requestAt e (ownedChange e d39) 32 (by decide)).trans e.inputs.addr1
  let m41 := advanceRegister c.base 40 m40 .x6 (c.q.addr1)
  obtain ⟨h40,l41⟩ := l40.load (j:=41) (ptr:=(c.request)) (a:=c.request+32) (word:=c.q.addr1) e
    (.Regidx 11) (.Regidx 6) 32 .x6 id rfl ok40 (alignRead e ok40) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr40))
    read40 put6 rfl (by decide) rfl
  have r40 : Recorded c (event c.base 40 (some (c.request+32,8))) m40 m41 := by
    apply h40.recorded
    change event c.base 40 ((m40.regs.get? .x11).map (fun y => (y + (32#64),8))) = _
    rw [ptr40]; rfl
  have ptr41 : m41.regs.get? .x5 = some c.row := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have val41 : m41.regs.get? .x6 = some (c.q.addr1) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  let m42 := storeAdvanced p c.base 41 m41 (c.row+40) (c.q.addr1)
  obtain ⟨h41,l42⟩ := l41.store (j:=42) (word:=c.q.addr1) (ptr:=c.row) (a:=c.row+40) e
    (.Regidx 6) (.Regidx 5) 40 rfl (rowW e nz 40 (by decide) (by decide)) (alignWrite e (rowW e nz 40 (by decide) (by decide))) rfl
    (reg5 _ _ ((prepare_read (by decide)).trans ptr41))
    (reg6 _ _ ((prepare_read (by decide)).trans val41)) rfl
  have r41 : Recorded c (event c.base 41 (some (c.row+40,8))) m41 m42 := by
    apply h41.recorded
    change event c.base 41 ((m41.regs.get? .x5).map (fun y => (y + (40#64),8))) = _
    rw [ptr41]; rfl
  have d41 : Delta p c.rest (spills c p s) m42 := putRow e nz d39 40 (by decide) (by decide) (c.q.addr1)
  have ptr42 : m42.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m42,m41,m40,m39,m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have ok42 : c.readable (c.request+40) 8 := ⟨rfl,.inr (.inr (.inl ⟨40,by decide,by decide,rfl⟩))⟩
  have read42 : loadWord p m42 (c.request+40) = c.q.addr2 := by
    exact (requestAt e (ownedChange e d41) 40 (by decide)).trans e.inputs.addr2
  let m43 := advanceRegister c.base 42 m42 .x6 (c.q.addr2)
  obtain ⟨h42,l43⟩ := l42.load (j:=43) (ptr:=(c.request)) (a:=c.request+40) (word:=c.q.addr2) e
    (.Regidx 11) (.Regidx 6) 40 .x6 id rfl ok42 (alignRead e ok42) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr42))
    read42 put6 rfl (by decide) rfl
  have r42 : Recorded c (event c.base 42 (some (c.request+40,8))) m42 m43 := by
    apply h42.recorded
    change event c.base 42 ((m42.regs.get? .x11).map (fun y => (y + (40#64),8))) = _
    rw [ptr42]; rfl
  have ptr43 : m43.regs.get? .x5 = some c.row := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have val43 : m43.regs.get? .x6 = some (c.q.addr2) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  let m44 := storeAdvanced p c.base 43 m43 (c.row+48) (c.q.addr2)
  obtain ⟨h43,l44⟩ := l43.store (j:=44) (word:=c.q.addr2) (ptr:=c.row) (a:=c.row+48) e
    (.Regidx 6) (.Regidx 5) 48 rfl (rowW e nz 48 (by decide) (by decide)) (alignWrite e (rowW e nz 48 (by decide) (by decide))) rfl
    (reg5 _ _ ((prepare_read (by decide)).trans ptr43))
    (reg6 _ _ ((prepare_read (by decide)).trans val43)) rfl
  have r43 : Recorded c (event c.base 43 (some (c.row+48,8))) m43 m44 := by
    apply h43.recorded
    change event c.base 43 ((m43.regs.get? .x5).map (fun y => (y + (48#64),8))) = _
    rw [ptr43]; rfl
  have d43 : Delta p c.rest (spills c p s) m44 := putRow e nz d41 48 (by decide) (by decide) (c.q.addr2)
  have ptr44 : m44.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have ok44 : c.readable (c.request+48) 8 := ⟨rfl,.inr (.inr (.inl ⟨48,by decide,by decide,rfl⟩))⟩
  have read44 : loadWord p m44 (c.request+48) = c.q.addr3 := by
    exact (requestAt e (ownedChange e d43) 48 (by decide)).trans e.inputs.addr3
  let m45 := advanceRegister c.base 44 m44 .x6 (c.q.addr3)
  obtain ⟨h44,l45⟩ := l44.load (j:=45) (ptr:=(c.request)) (a:=c.request+48) (word:=c.q.addr3) e
    (.Regidx 11) (.Regidx 6) 48 .x6 id rfl ok44 (alignRead e ok44) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr44))
    read44 put6 rfl (by decide) rfl
  have r44 : Recorded c (event c.base 44 (some (c.request+48,8))) m44 m45 := by
    apply h44.recorded
    change event c.base 44 ((m44.regs.get? .x11).map (fun y => (y + (48#64),8))) = _
    rw [ptr44]; rfl
  have ptr45 : m45.regs.get? .x5 = some c.row := by
    simp (disch := decide) only [m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have val45 : m45.regs.get? .x6 = some (c.q.addr3) := by
    simp (disch := decide) only [m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  let m46 := storeAdvanced p c.base 45 m45 (c.row+56) (c.q.addr3)
  obtain ⟨h45,l46⟩ := l45.store (j:=46) (word:=c.q.addr3) (ptr:=c.row) (a:=c.row+56) e
    (.Regidx 6) (.Regidx 5) 56 rfl (rowW e nz 56 (by decide) (by decide)) (alignWrite e (rowW e nz 56 (by decide) (by decide))) rfl
    (reg5 _ _ ((prepare_read (by decide)).trans ptr45))
    (reg6 _ _ ((prepare_read (by decide)).trans val45)) rfl
  have r45 : Recorded c (event c.base 45 (some (c.row+56,8))) m45 m46 := by
    apply h45.recorded
    change event c.base 45 ((m45.regs.get? .x5).map (fun y => (y + (56#64),8))) = _
    rw [ptr45]; rfl
  have d45 : Delta p c.rest (spills c p s) m46 := putRow e nz d43 56 (by decide) (by decide) (c.q.addr3)
  have ptr46 : m46.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have ok46 : c.readable (c.request+56) 8 := ⟨rfl,.inr (.inr (.inl ⟨56,by decide,by decide,rfl⟩))⟩
  have read46 : loadWord p m46 (c.request+56) = word c.q.idLen := by
    exact (requestAt e (ownedChange e d45) 56 (by decide)).trans e.inputs.idLen
  let m47 := advanceRegister c.base 46 m46 .x17 (word c.q.idLen)
  obtain ⟨h46,l47⟩ := l46.load (j:=47) (ptr:=(c.request)) (a:=c.request+56) (word:=word c.q.idLen) e
    (.Regidx 11) (.Regidx 17) 56 .x17 id rfl ok46 (alignRead e ok46) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr46))
    read46 put17 rfl (by decide) rfl
  have r46 : Recorded c (event c.base 46 (some (c.request+56,8))) m46 m47 := by
    apply h46.recorded
    change event c.base 46 ((m46.regs.get? .x11).map (fun y => (y + (56#64),8))) = _
    rw [ptr46]; rfl
  have ptr47 : m47.regs.get? .x5 = some c.row := by
    simp (disch := decide) only [m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  have val47 : m47.regs.get? .x17 = some (word c.q.idLen) := by
    simp (disch := decide) only [m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]
  let m48 := storeAdvanced p c.base 47 m47 (c.row+72) (word c.q.idLen)
  obtain ⟨h47,l48⟩ := l47.store (j:=48) (word:=word c.q.idLen) (ptr:=c.row) (a:=c.row+72) e
    (.Regidx 17) (.Regidx 5) 72 rfl (rowW e nz 72 (by decide) (by decide)) (alignWrite e (rowW e nz 72 (by decide) (by decide))) rfl
    (reg5 _ _ ((prepare_read (by decide)).trans ptr47))
    (reg17 _ _ ((prepare_read (by decide)).trans val47)) rfl
  have r47 : Recorded c (event c.base 47 (some (c.row+72,8))) m47 m48 := by
    apply h47.recorded
    change event c.base 47 ((m47.regs.get? .x5).map (fun y => (y + (72#64),8))) = _
    rw [ptr47]; rfl
  refine ⟨m48,r36 (r37 (r38 (r39 (r40 (r41 (r42 (r43 (r44 (r45 (r46 (r47 (.done _)))))))))))),l48,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (storeEq (storeEq (storeEq (storeEq (storeEq (storeEq mem (c.row+24) (c.q.token) p) (c.row+32) (c.q.addr0) p) (c.row+40) (c.q.addr1) p) (c.row+48) (c.q.addr2) p) (c.row+56) (c.q.addr3) p) (c.row+72) (word c.q.idLen) p)
  all_goals simp (disch := decide) only [m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,x14,x15,x16,x17,BitVec.add_zero]

end Libp2p.OnDial.RISCV64
