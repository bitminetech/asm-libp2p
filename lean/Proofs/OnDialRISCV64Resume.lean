import Proofs.OnDialRISCV64Allocate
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



open SeenFind (AtByte)

theorem actionPart (e : Boundary c p s) {i : Nat} (h : i+8 ≤ c.q.size) {x : Address}
    (ha : AtByte (c.actions+word i) 8 x) : c.actionMem.Contains x := by
  obtain ⟨⟨j,hj⟩,rfl⟩ := ha
  unfold word
  rw [address_offset]
  exact region_contains_offset _ e.actionValid _ (show i+j < c.q.size by omega)

theorem actionRead (e : Boundary c p s) (h : Delta p c.core (spills c p s) t)
    (i : Nat) (hi : i+8 ≤ c.q.size) :
    loadWord p t (c.actions+word i) = loadWord p s (c.actions+word i) := by
  let quiet := fun a => c.localMem.Contains a ∨ c.stateMem.Contains a ∨ c.extra.Contains a
  have changes : Delta p quiet s t :=
    ((spillChange e).widen (fun _ g => .inl g)).chain h (fun _ a => a.imp (tailLocal e) id)
  refine Delta.read e changes (fun _ a => a.imp_right (fun b => b.imp_right Or.inl))
    (fun _ g => .inr (.inr (.inr (actionPart e hi g)))) ?_
  intro x g
  have inside := actionPart e hi g
  rintro (localMem | heap | extra)
  · exact e.reserved x localMem (.inr (.inr inside))
  · exact e.separate x inside heap
  · exact e.extraApart x extra inside

def reloadPath (c : Call) : List Observation := [event c.base 14 (some (c.frame+16,8)),
  event c.base 15 (some (c.frame+24,8)),
  event c.base 16 (some (c.frame+32,8)),
  event c.base 17 (some (c.frame+56,8))]

def roomPath (c : Call) : List Observation := [event c.base 18 (some (c.actions+16,8)),
  event c.base 19,
  event c.base 20 (some (c.actions,8)),
  event c.base 21,
  event c.base 22,
  event c.base 23 (some (c.request+16,8)),
  event c.base 24]

theorem reload (e : Boundary c p s) (l : Live c p s t 14)
    (mem : t.mem = (allocated c p s).mem) (h : Delta p c.core (spills c p s) t)
    (v : Current c p s) (x2 : t.regs.get? .x2 = some (c.frame)) :
    ∃ u, SegmentAt c t (reloadPath c) u ∧ Live c p s u 18 ∧ u.mem = t.mem ∧
      u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x11 = some (c.request) ∧
      u.regs.get? .x12 = some (c.actions) ∧
      u.regs.get? .x13 = some (offset c.q) := by
  let m14 := t
  have l14 := l
  have ptr14 : m14.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m14,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have ok14 : c.readable (c.frame+16) 8  := ⟨rfl,.inl (.inl (.inr (.inl rfl)) : c.writable (c.frame+16))⟩
  have read14 : loadWord p m14 (c.frame+16) = c.state := by
    exact keep16 e (extend h)
  let m15 := advanceRegister c.base 14 m14 .x10 (c.state)
  obtain ⟨h14,l15⟩ := l14.load (j:=15) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok14 (alignRead e ok14) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr14))
    read14 put10 rfl (by decide) rfl
  have r14 : Recorded c (event c.base 14 (some (c.frame+16,8))) m14 m15 := by
    apply h14.recorded
    change event c.base 14 ((m14.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr14]; rfl
  have ptr15 : m15.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m15,m14,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have ok15 : c.readable (c.frame+24) 8  := ⟨rfl,.inl (.inl (.inr (.inr (.inl rfl))) : c.writable (c.frame+24))⟩
  have read15 : loadWord p m15 (c.frame+24) = c.request := by
    exact keep24 e (extend h)
  let m16 := advanceRegister c.base 15 m15 .x11 (c.request)
  obtain ⟨h15,l16⟩ := l15.load (j:=16) (ptr:=c.frame) (a:=c.frame+24) (word:=c.request) e
    (.Regidx 2) (.Regidx 11) 24 .x11 id rfl ok15 (alignRead e ok15) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr15))
    read15 put11 rfl (by decide) rfl
  have r15 : Recorded c (event c.base 15 (some (c.frame+24,8))) m15 m16 := by
    apply h15.recorded
    change event c.base 15 ((m15.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr15]; rfl
  have ptr16 : m16.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have ok16 : c.readable (c.frame+32) 8  := ⟨rfl,.inl (.inl (.inr (.inr (.inr (.inl rfl)))) : c.writable (c.frame+32))⟩
  have read16 : loadWord p m16 (c.frame+32) = c.actions := by
    exact keep32 e (extend h)
  let m17 := advanceRegister c.base 16 m16 .x12 (c.actions)
  obtain ⟨h16,l17⟩ := l16.load (j:=17) (ptr:=c.frame) (a:=c.frame+32) (word:=c.actions) e
    (.Regidx 2) (.Regidx 12) 32 .x12 id rfl ok16 (alignRead e ok16) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr16))
    read16 put12 rfl (by decide) rfl
  have r16 : Recorded c (event c.base 16 (some (c.frame+32,8))) m16 m17 := by
    apply h16.recorded
    change event c.base 16 ((m16.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr16]; rfl
  have ptr17 : m17.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]
  have ok17 : c.readable (c.frame+56) 8  := ⟨rfl,.inl (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) : c.writable (c.frame+56))⟩
  have read17 : loadWord p m17 (c.frame+56) = offset c.q := by
    exact (congrFun (sameRead p mem) _).trans v.1
  let m18 := advanceRegister c.base 17 m17 .x13 (offset c.q)
  obtain ⟨h17,l18⟩ := l17.load (j:=18) (ptr:=c.frame) (a:=c.frame+56) (word:=offset c.q) e
    (.Regidx 2) (.Regidx 13) 56 .x13 id rfl ok17 (alignRead e ok17) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr17))
    read17 put13 rfl (by decide) rfl
  have r17 : Recorded c (event c.base 17 (some (c.frame+56,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x2).map (fun y => (y + (56#64),8))) = _
    rw [ptr17]; rfl
  refine ⟨m18,r14 (r15 (r16 (r17 (.done _)))),l18,rfl,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m18,m17,m16,m15,m14,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,BitVec.add_zero]

theorem resume (e : Boundary c p s) (l : Live c p s t 18)
    (h : Delta p c.core (spills c p s) t)
    (x2 : t.regs.get? .x2 = some (c.frame))
    (x10 : t.regs.get? .x10 = some (c.state))
    (x11 : t.regs.get? .x11 = some (c.request))
    (x12 : t.regs.get? .x12 = some (c.actions))
    (x13 : t.regs.get? .x13 = some (offset c.q)) :
    ∃ u, SegmentAt c t (roomPath c) u ∧ Live c p s u (if offset c.q ≠ 0#64 then 36 else 25) ∧
      u.mem = t.mem ∧ u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x11 = some (c.request) ∧
      u.regs.get? .x12 = some (c.actions) ∧
      u.regs.get? .x13 = some (offset c.q) ∧
      u.regs.get? .x14 = some (word c.q.count) ∧
      u.regs.get? .x15 = some (c.dest) ∧
      u.regs.get? .x16 = some (word (room c.q)) ∧
      u.regs.get? .x17 = some (c.q.token) := by
  have size := (actionBounds e.valid).1
  let m18 := t
  have l18 := l
  have ptr18 : m18.regs.get? .x12 = some (c.actions) := by
    simp (disch := decide) only [m18,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,BitVec.add_zero]
  have ok18 : c.readable (c.actions+16) 8 := ⟨rfl,.inl (.inr (.inr ⟨16,by decide,by omega,rfl⟩))⟩
  have read18 : loadWord p m18 (c.actions+16) = word c.q.count := by
    exact (actionRead e h 16 (by omega)).trans e.inputs.count
  let m19 := advanceRegister c.base 18 m18 .x14 (word c.q.count)
  obtain ⟨h18,l19⟩ := l18.load (j:=19) (ptr:=(c.actions)) (a:=c.actions+16) (word:=word c.q.count) e
    (.Regidx 12) (.Regidx 14) 16 .x14 id rfl ok18 (alignRead e ok18) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans ptr18))
    read18 put14 rfl (by decide) rfl
  have r18 : Recorded c (event c.base 18 (some (c.actions+16,8))) m18 m19 := by
    apply h18.recorded
    change event c.base 18 ((m18.regs.get? .x12).map (fun y => (y + (16#64),8))) = _
    rw [ptr18]; rfl
  have src19 : m19.regs.get? .x14 = some (word c.q.count) := by
    simp (disch := decide) only [m19,m18,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,BitVec.add_zero]
  have ex19 := Observed.RISCV64.execute_addi (prepared c.base 19 m19) _ (.Regidx 14) (.Regidx 15) 24 _
    (reg14 _ _ ((prepare_read (by decide)).trans src19)) (put15 _ _)
  let m20 := advanceRegister c.base 19 m19 .x15 (word c.q.count+24)
  obtain ⟨h19,l20⟩ := l19.writeReg (j:=20) e .x15 (word c.q.count+24) rfl (by decide) rfl ex19
  have r19 : Recorded c (event c.base 19) m19 m20 := h19.recorded rfl
  have ptr20 : m20.regs.get? .x12 = some (c.actions) := by
    simp (disch := decide) only [m20,m19,m18,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,BitVec.add_zero]
  have ok20 : c.readable (c.actions) 8 := ⟨rfl,.inl (.inr (.inr ⟨0,by decide,by omega,(BitVec.add_zero _).symm⟩))⟩
  have read20 : loadWord p m20 (c.actions) = word c.q.size := by
    simpa [word] using (actionRead e h 0 (by omega)).trans (by simpa [word] using e.inputs.size : loadWord p s (c.actions+word 0) = word c.q.size)
  let m21 := advanceRegister c.base 20 m20 .x16 (word c.q.size)
  obtain ⟨h20,l21⟩ := l20.load (j:=21) (ptr:=(c.actions)) (a:=c.actions) (word:=word c.q.size) e
    (.Regidx 12) (.Regidx 16) 0 .x16 id rfl ok20 (alignRead e ok20) (BitVec.add_zero _)
    (reg12 _ _ ((prepare_read (by decide)).trans ptr20))
    read20 put16 rfl (by decide) rfl
  have r20 : Recorded c (event c.base 20 (some (c.actions,8))) m20 m21 := by
    apply h20.recorded
    change event c.base 20 ((m20.regs.get? .x12).map (fun y => (y + (0#64),8))) = _
    rw [ptr20]; simp
  have lhs21 : m21.regs.get? .x16 = some (word c.q.size) := by
    simp (disch := decide) only [m21,m20,m19,m18,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,BitVec.add_zero]
  have rhs21 : m21.regs.get? .x15 = some (word c.q.count+24) := by
    simp (disch := decide) only [m21,m20,m19,m18,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,BitVec.add_zero]
  have ex21 := Observed.RISCV64.execute_sub (prepared c.base 21 m21) _ (.Regidx 15) (.Regidx 16) (.Regidx 16) _ _
    (reg16 _ _ ((prepare_read (by decide)).trans lhs21)) (reg15 _ _ ((prepare_read (by decide)).trans rhs21)) (put16 _ _)
  rw [available e.valid] at ex21
  let m22 := advanceRegister c.base 21 m21 .x16 (word (room c.q))
  obtain ⟨h21,l22⟩ := l21.writeReg (j:=22) e .x16 (word (room c.q)) rfl (by decide) rfl ex21
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  have lhs22 : m22.regs.get? .x12 = some (c.actions) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,BitVec.add_zero]
  have rhs22 : m22.regs.get? .x15 = some (word c.q.count+24) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,BitVec.add_zero]
  have ex22 := Observed.RISCV64.execute_add (prepared c.base 22 m22) _ (.Regidx 15) (.Regidx 12) (.Regidx 15) _ _
    (reg12 _ _ ((prepare_read (by decide)).trans lhs22)) (reg15 _ _ ((prepare_read (by decide)).trans rhs22)) (put15 _ _)
  let m23 := advanceRegister c.base 22 m22 .x15 (c.dest)
  obtain ⟨h22,l23⟩ := l22.writeReg (j:=23) e .x15 (c.dest) rfl (by decide) rfl ex22
  have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl
  have ptr23 : m23.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m23,m22,m21,m20,m19,m18,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,BitVec.add_zero]
  have ok23 : c.readable (c.request+16) 8 := ⟨rfl,.inr (.inr (.inl ⟨16,by decide,by decide,rfl⟩))⟩
  have read23 : loadWord p m23 (c.request+16) = c.q.token := by
    exact (requestAt e (ownedChange e (extend h)) 16 (by decide)).trans e.inputs.token
  let m24 := advanceRegister c.base 23 m23 .x17 (c.q.token)
  obtain ⟨h23,l24⟩ := l23.load (j:=24) (ptr:=(c.request)) (a:=c.request+16) (word:=c.q.token) e
    (.Regidx 11) (.Regidx 17) 16 .x17 id rfl ok23 (alignRead e ok23) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr23))
    read23 put17 rfl (by decide) rfl
  have r23 : Recorded c (event c.base 23 (some (c.request+16,8))) m23 m24 := by
    apply h23.recorded
    change event c.base 23 ((m23.regs.get? .x11).map (fun y => (y + (16#64),8))) = _
    rw [ptr23]; rfl

  have bl : m24.regs.get? .x13 = some (offset c.q) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,m19,m18,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,BitVec.add_zero]
  let m25 := go c.base 24 36 m24 (offset c.q ≠ 0#64)
  obtain ⟨h24,l25⟩ := l24.choose (j:=36) (k:=25) e rfl (offset c.q ≠ 0#64) (branch24 e l24 bl)
  have r24 : Recorded c (event c.base 24) m24 m25 := h24.recorded rfl
  refine ⟨m25,r18 (r19 (r20 (r21 (r22 (r23 (r24 (.done _))))))),l25,go_mem _ _ _ _ _,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m25,m24,m23,m22,m21,m20,m19,m18,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x10,x11,x12,x13,BitVec.add_zero]

end Libp2p.OnDial.RISCV64
