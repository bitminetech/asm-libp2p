import Proofs.SeenAddRISCV64Words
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


def lastWordsPath (c : Call) : List Observation := [event c.base 39 (some (c.request+88,8)),
  event c.base 40 (some (c.row+32,8)),
  event c.base 41 (some (c.request+96,8)),
  event c.base 42 (some (c.row+40,8)),
  event c.base 43 (some (c.request+104,8)),
  event c.base 44 (some (c.row+48,8)),
  event c.base 45 (some (c.request+112,8)),
  event c.base 46 (some (c.row+64,8))]

theorem lastWords (e : Boundary c p s) (l : Live c p s t 39) (mem : t.mem = (first c p s).mem)
    (post : Post c p s t) (x2 : t.regs.get? .x2 = some (c.frame))
    (x10 : t.regs.get? .x10 = some (c.state))
    (x11 : t.regs.get? .x11 = some (c.request))
    (x13 : t.regs.get? .x13 = some (word c.q.head))
    (x14 : t.regs.get? .x14 = some (c.row)) :
    ∃ u, SegmentAt c t (lastWordsPath c) u ∧ Live c p s u 47 ∧ u.mem = (second c p s).mem ∧
      Post c p s u ∧ u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x11 = some (c.request) ∧
      u.regs.get? .x13 = some (word c.q.head) ∧
      u.regs.get? .x14 = some (c.row) := by
  let m39 := t
  have l39 := l
  have ptr39 : m39.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m39,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have ok39 : c.readable (c.request+88) 8 := ⟨rfl,.inr (.inr (.inr (.inr ⟨88,by decide,by decide,rfl⟩)))⟩
  have read39 : loadWord p m39 (c.request+88) = c.q.id3 := by
    have h := requestAt e (ownedChange e post.delta) 88 (by decide)
    exact h.trans e.inputs.id3
  let m40 := advanceRegister c.base 39 m39 .x15 (c.q.id3)
  obtain ⟨h39,l40⟩ := l39.load (j:=40) (ptr:=(c.request)) (a:=c.request+88) (word:=c.q.id3) e
    (.Regidx 11) (.Regidx 15) 88 .x15 id rfl ok39 (alignRead e ok39) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr39))
    read39 put15 rfl (by decide) rfl
  have r39 : Recorded c (event c.base 39 (some (c.request+88,8))) m39 m40 := by
    apply h39.recorded
    change event c.base 39 ((m39.regs.get? .x11).map (fun y => (y + (88#64),8))) = _
    rw [ptr39]; rfl
  have ptr40 : m40.regs.get? .x14 = some c.row := by
    simp (disch := decide) only [m40,m39,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have val40 : m40.regs.get? .x15 = some (c.q.id3) := by
    simp (disch := decide) only [m40,m39,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  let m41 := storeAdvanced p c.base 40 m40 (c.row+32) (c.q.id3)
  obtain ⟨h40,l41⟩ := l40.store (j:=41) (word:=c.q.id3) (ptr:=c.row) (a:=c.row+32) e
    (.Regidx 15) (.Regidx 14) 32 rfl (rowWord c 32 (by decide) (by decide)) (alignWrite e (rowWord c 32 (by decide) (by decide))) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr40))
    (reg15 _ _ ((prepare_read (by decide)).trans val40)) rfl
  have r40 : Recorded c (event c.base 40 (some (c.row+32,8))) m40 m41 := by
    apply h40.recorded
    change event c.base 40 ((m40.regs.get? .x14).map (fun y => (y + (32#64),8))) = _
    rw [ptr40]; rfl
  have post41 : Post c p s m41 := (Post.write e post 32 (by decide) (by decide) (c.q.id3)).same rfl
  have mem41 : m41.mem = (storeWord p (first c p s) (c.row+32) (c.q.id3)).mem := storeEq mem (c.row+32) (c.q.id3) p
  have ptr41 : m41.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m41,m40,m39,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have ok41 : c.readable (c.request+96) 8 := ⟨rfl,.inr (.inr (.inr (.inr ⟨96,by decide,by decide,rfl⟩)))⟩
  have read41 : loadWord p m41 (c.request+96) = c.q.now := by
    have h := requestAt e (ownedChange e post41.delta) 96 (by decide)
    exact h.trans e.inputs.now
  let m42 := advanceRegister c.base 41 m41 .x15 (c.q.now)
  obtain ⟨h41,l42⟩ := l41.load (j:=42) (ptr:=(c.request)) (a:=c.request+96) (word:=c.q.now) e
    (.Regidx 11) (.Regidx 15) 96 .x15 id rfl ok41 (alignRead e ok41) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr41))
    read41 put15 rfl (by decide) rfl
  have r41 : Recorded c (event c.base 41 (some (c.request+96,8))) m41 m42 := by
    apply h41.recorded
    change event c.base 41 ((m41.regs.get? .x11).map (fun y => (y + (96#64),8))) = _
    rw [ptr41]; rfl
  have ptr42 : m42.regs.get? .x14 = some c.row := by
    simp (disch := decide) only [m42,m41,m40,m39,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have val42 : m42.regs.get? .x15 = some (c.q.now) := by
    simp (disch := decide) only [m42,m41,m40,m39,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  let m43 := storeAdvanced p c.base 42 m42 (c.row+40) (c.q.now)
  obtain ⟨h42,l43⟩ := l42.store (j:=43) (word:=c.q.now) (ptr:=c.row) (a:=c.row+40) e
    (.Regidx 15) (.Regidx 14) 40 rfl (rowWord c 40 (by decide) (by decide)) (alignWrite e (rowWord c 40 (by decide) (by decide))) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr42))
    (reg15 _ _ ((prepare_read (by decide)).trans val42)) rfl
  have r42 : Recorded c (event c.base 42 (some (c.row+40,8))) m42 m43 := by
    apply h42.recorded
    change event c.base 42 ((m42.regs.get? .x14).map (fun y => (y + (40#64),8))) = _
    rw [ptr42]; rfl
  have post43 : Post c p s m43 := (Post.write e post41 40 (by decide) (by decide) (c.q.now)).same rfl
  have mem43 : m43.mem = (storeWord p (storeWord p (first c p s) (c.row+32) (c.q.id3)) (c.row+40) (c.q.now)).mem := storeEq mem41 (c.row+40) (c.q.now) p
  have ptr43 : m43.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have ok43 : c.readable (c.request+104) 8 := ⟨rfl,.inr (.inr (.inr (.inr ⟨104,by decide,by decide,rfl⟩)))⟩
  have read43 : loadWord p m43 (c.request+104) = c.q.status := by
    have h := requestAt e (ownedChange e post43.delta) 104 (by decide)
    exact h.trans e.inputs.status
  let m44 := advanceRegister c.base 43 m43 .x15 (c.q.status)
  obtain ⟨h43,l44⟩ := l43.load (j:=44) (ptr:=(c.request)) (a:=c.request+104) (word:=c.q.status) e
    (.Regidx 11) (.Regidx 15) 104 .x15 id rfl ok43 (alignRead e ok43) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr43))
    read43 put15 rfl (by decide) rfl
  have r43 : Recorded c (event c.base 43 (some (c.request+104,8))) m43 m44 := by
    apply h43.recorded
    change event c.base 43 ((m43.regs.get? .x11).map (fun y => (y + (104#64),8))) = _
    rw [ptr43]; rfl
  have ptr44 : m44.regs.get? .x14 = some c.row := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,m39,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have val44 : m44.regs.get? .x15 = some (c.q.status) := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,m39,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  let m45 := storeAdvanced p c.base 44 m44 (c.row+48) (c.q.status)
  obtain ⟨h44,l45⟩ := l44.store (j:=45) (word:=c.q.status) (ptr:=c.row) (a:=c.row+48) e
    (.Regidx 15) (.Regidx 14) 48 rfl (rowWord c 48 (by decide) (by decide)) (alignWrite e (rowWord c 48 (by decide) (by decide))) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr44))
    (reg15 _ _ ((prepare_read (by decide)).trans val44)) rfl
  have r44 : Recorded c (event c.base 44 (some (c.row+48,8))) m44 m45 := by
    apply h44.recorded
    change event c.base 44 ((m44.regs.get? .x14).map (fun y => (y + (48#64),8))) = _
    rw [ptr44]; rfl
  have post45 : Post c p s m45 := (Post.write e post43 48 (by decide) (by decide) (c.q.status)).same rfl
  have mem45 : m45.mem = (storeWord p (storeWord p (storeWord p (first c p s) (c.row+32) (c.q.id3)) (c.row+40) (c.q.now)) (c.row+48) (c.q.status)).mem := storeEq mem43 (c.row+48) (c.q.status) p
  have ptr45 : m45.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m45,m44,m43,m42,m41,m40,m39,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have ok45 : c.readable (c.request+112) 8 := ⟨rfl,.inr (.inr (.inr (.inr ⟨112,by decide,by decide,rfl⟩)))⟩
  have read45 : loadWord p m45 (c.request+112) = c.q.topic := by
    have h := requestAt e (ownedChange e post45.delta) 112 (by decide)
    exact h.trans e.inputs.topic
  let m46 := advanceRegister c.base 45 m45 .x15 (c.q.topic)
  obtain ⟨h45,l46⟩ := l45.load (j:=46) (ptr:=(c.request)) (a:=c.request+112) (word:=c.q.topic) e
    (.Regidx 11) (.Regidx 15) 112 .x15 id rfl ok45 (alignRead e ok45) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr45))
    read45 put15 rfl (by decide) rfl
  have r45 : Recorded c (event c.base 45 (some (c.request+112,8))) m45 m46 := by
    apply h45.recorded
    change event c.base 45 ((m45.regs.get? .x11).map (fun y => (y + (112#64),8))) = _
    rw [ptr45]; rfl
  have ptr46 : m46.regs.get? .x14 = some c.row := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,m39,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  have val46 : m46.regs.get? .x15 = some (c.q.topic) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,m39,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]
  let m47 := storeAdvanced p c.base 46 m46 (c.row+64) (c.q.topic)
  obtain ⟨h46,l47⟩ := l46.store (j:=47) (word:=c.q.topic) (ptr:=c.row) (a:=c.row+64) e
    (.Regidx 15) (.Regidx 14) 64 rfl (rowWord c 64 (by decide) (by decide)) (alignWrite e (rowWord c 64 (by decide) (by decide))) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr46))
    (reg15 _ _ ((prepare_read (by decide)).trans val46)) rfl
  have r46 : Recorded c (event c.base 46 (some (c.row+64,8))) m46 m47 := by
    apply h46.recorded
    change event c.base 46 ((m46.regs.get? .x14).map (fun y => (y + (64#64),8))) = _
    rw [ptr46]; rfl
  have post47 : Post c p s m47 := (Post.write e post45 64 (by decide) (by decide) (c.q.topic)).same rfl
  have mem47 : m47.mem = (storeWord p (storeWord p (storeWord p (storeWord p (first c p s) (c.row+32) (c.q.id3)) (c.row+40) (c.q.now)) (c.row+48) (c.q.status)) (c.row+64) (c.q.topic)).mem := storeEq mem45 (c.row+64) (c.q.topic) p
  refine ⟨m47,r39 (r40 (r41 (r42 (r43 (r44 (r45 (r46 (.done _)))))))),l47,mem47,post47,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m47,m46,m45,m44,m43,m42,m41,m40,m39,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x13,x14,BitVec.add_zero]


end Libp2p.SeenAdd.RISCV64
