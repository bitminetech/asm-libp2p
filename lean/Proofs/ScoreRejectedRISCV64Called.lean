import Proofs.ScoreRejectedRISCV64Test
import Proofs.ScoreRejectedRISCV64Init
noncomputable section
namespace Libp2p.ScoreRejected.RISCV64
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



variable {m : Machine} {x : Delivery} {xs : List Delivery} {a : Address}

theorem prepShape (c : Call) (p : Mapping) (m : Machine) (a : Word) (x : Delivery) (xs : List Delivery) :
    prepare (storeWord p) c.input a x xs m =
      storeWord p (storeWord p (storeWord p m (c.frame+24) (a+2))
        (c.frame+32) (word xs.length)) (c.frame+40) (word x.peer) := by
  have k : c.input-16 = c.frame+24 := by rw [Call.input,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl
  have l : c.input-8 = c.frame+32 := by rw [Call.input,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl
  simp only [prepare,k,l];rfl

theorem prepSaved (e : Boundary c p s) (h : Saved c p s m)
    (a : Word) (x : Delivery) (xs : List Delivery) :
    Saved c p s (prepare (storeWord p) c.input a x xs m) := by
  rw [prepShape]
  have d0 := h
  have w0 : c.writable (c.frame+24) := .inr (.inr (.inl rfl))
  have d1 := Delta.word e d0 w0 (part (k:=0) (by decide) (by rw [BitVec.add_assoc]; rfl)) (a+2)
  have w1 : c.writable (c.frame+32) := .inr (.inr (.inr (.inl rfl)))
  have d2 := Delta.word e d1 w1 (part (k:=8) (by decide) (by rw [BitVec.add_assoc]; rfl)) (word xs.length)
  have w2 : c.writable (c.frame+40) := .inr (.inr (.inr (.inr (.inl rfl))))
  have d3 := Delta.word e d2 w2 (part (k:=16) (by decide) (by rw [BitVec.add_assoc]; rfl)) (word x.peer)

  exact d3

theorem sameHalf (p : Mapping) (eq : t.mem = u.mem) (a : Word) : half p t a = half p u a := by
  unfold half
  apply congrArg
  apply mapped_equal
  intro i hi
  exact congrArg (fun x : Option Byte => x.getD 0) (by rw [eq])

structure Arguments (c : Call) (p : Mapping) (s t u m : Machine) (a : Word)
    (x : Delivery) (xs : List Delivery) : Prop where
  stable : Stable p s u
  pc : u.regs.get? .PC = some (c.base+2064)
  link : u.regs.get? .x1 = some (c.base+76)
  sp : u.regs.get? .x2 = some c.frame
  state : u.regs.get? .x10 = some c.state
  input : u.regs.get? .x11 = some c.input
  mem : u.mem = (prepare (storeWord p) c.input a x xs m).mem
  fp : controls u = controls t

theorem called (e : Boundary c p s) (h : Ready c p s t 9 m)
    (ptr : t.regs.get? .x12 = some a) (count : t.regs.get? .x14 = some (word (x::xs).length))
    (bound : (x::xs).length ≤ 13) (saved : Saved c p s m)
    (v : half p m a = word x.peer) (ok : c.readable a 2) (align : a.toNat % 2 = 0) :
    ∃ u, Segment c.base c.caller t (invoke c a) u ∧ Arguments c p s t u m a x xs := by
  obtain ⟨m10,r9,h10,cur,len,fc⟩ := test e h count
  have ne : word (x::xs).length ≠ 0 := by
    intro eq
    have z := congrArg BitVec.toNat eq
    simp [word] at z
    simp at bound
    omega
  rw [if_neg ne] at h10
  obtain ⟨l10,sp,mem⟩ := h10
  have cursor := cur.trans ptr
  let m11 := advanceRegister c.base 10 m10 .x15 (word x.peer)
  obtain ⟨r10,l11⟩ := peer e l10 cursor ((sameHalf p mem a).trans v) ok align
  have src11 : m11.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m11,go_other,advance_other,advance_known,sp,cursor,len,enterCounter_other,store_other,controls]
  let m12 := advanceRegister c.base 11 m11 .x12 (a+2)
  have ex11 := Observed.RISCV64.execute_addi (prepared c.base 11 m11)
    (put (prepared c.base 11 m11) .x12 (a+2)) (.Regidx 12) (.Regidx 12) (2) (a)
    (reg12 _ _ ((prepare_read (by decide)).trans src11)) rfl
  obtain ⟨h11,l12⟩ := l11.writeReg (j:=12) e .x12 (a+2) rfl (by decide) rfl ex11
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl

  have dec : word (x::xs).length + sign_extend (m := 64) (-1#12) = word xs.length := by
    rw [List.length_cons,word,BitVec.ofNat_add,BitVec.add_assoc]
    exact BitVec.add_zero _
  have src12 : m12.regs.get? .x14 = some (word (x::xs).length) := by
    simp (disch := decide) only [m12,m11,go_other,advance_other,advance_known,sp,cursor,len,enterCounter_other,store_other,controls]
  let m13 := advanceRegister c.base 12 m12 .x14 (word xs.length)
  have ex12 := Observed.RISCV64.execute_addi (prepared c.base 12 m12)
    (put (prepared c.base 12 m12) .x14 (word xs.length)) (.Regidx 14) (.Regidx 14) (-1#12) (word (x::xs).length)
    (reg14 _ _ ((prepare_read (by decide)).trans src12)) (by rw [dec];rfl)
  obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x14 (word xs.length) rfl (by decide) rfl ex12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
  have sp13 : m13.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m13,m12,m11,go_other,advance_other,advance_known,sp,cursor,len,enterCounter_other,store_other,controls]
  have val13 : m13.regs.get? .x12 = some (a+2) := by
    simp (disch := decide) only [m13,m12,m11,go_other,advance_other,advance_known,sp,cursor,len,enterCounter_other,store_other,controls]
  have ok13 : c.writable (c.frame+24) := .inr (.inr (.inl rfl))
  let m14 := storeAdvanced p c.base 13 m13 (c.frame+24) (a+2)
  obtain ⟨h13,l14⟩ := l13.store (j:=14) (word:=a+2) (ptr:=c.frame) (a:=c.frame+24) e
    (.Regidx 12) (.Regidx 2) 24 rfl ok13 (alignWrite e ok13) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp13))
    (reg12 _ _ ((prepare_read (by decide)).trans val13)) rfl
  have r13 : Recorded c (event c.base 13 (some (c.frame+24,8))) m13 m14 := by
    apply h13.recorded
    change event c.base 13 ((m13.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [sp13]; rfl
  have sp14 : m14.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m14,m13,m12,m11,go_other,advance_other,advance_known,sp,cursor,len,enterCounter_other,store_other,controls]
  have val14 : m14.regs.get? .x14 = some (word xs.length) := by
    simp (disch := decide) only [m14,m13,m12,m11,go_other,advance_other,advance_known,sp,cursor,len,enterCounter_other,store_other,controls]
  have ok14 : c.writable (c.frame+32) := .inr (.inr (.inr (.inl rfl)))
  let m15 := storeAdvanced p c.base 14 m14 (c.frame+32) (word xs.length)
  obtain ⟨h14,l15⟩ := l14.store (j:=15) (word:=word xs.length) (ptr:=c.frame) (a:=c.frame+32) e
    (.Regidx 14) (.Regidx 2) 32 rfl ok14 (alignWrite e ok14) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp14))
    (reg14 _ _ ((prepare_read (by decide)).trans val14)) rfl
  have r14 : Recorded c (event c.base 14 (some (c.frame+32,8))) m14 m15 := by
    apply h14.recorded
    change event c.base 14 ((m14.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [sp14]; rfl
  have sp15 : m15.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,go_other,advance_other,advance_known,sp,cursor,len,enterCounter_other,store_other,controls]
  have val15 : m15.regs.get? .x15 = some (word x.peer) := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,go_other,advance_other,advance_known,sp,cursor,len,enterCounter_other,store_other,controls]
  have ok15 : c.writable (c.frame+40) := .inr (.inr (.inr (.inr (.inl rfl))))
  let m16 := storeAdvanced p c.base 15 m15 (c.frame+40) (word x.peer)
  obtain ⟨h15,l16⟩ := l15.store (j:=16) (word:=word x.peer) (ptr:=c.frame) (a:=c.frame+40) e
    (.Regidx 15) (.Regidx 2) 40 rfl ok15 (alignWrite e ok15) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp15))
    (reg15 _ _ ((prepare_read (by decide)).trans val15)) rfl
  have r15 : Recorded c (event c.base 15 (some (c.frame+40,8))) m15 m16 := by
    apply h15.recorded
    change event c.base 15 ((m15.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [sp15]; rfl

  have prep : m16.mem = (prepare (storeWord p) c.input a x xs m).mem := by
    rw [prepShape]
    have e13 : m13.mem = m.mem := mem
    exact storeEq (storeEq (storeEq e13 (c.frame+24) (a+2) p) (c.frame+32) (word xs.length) p)
      (c.frame+40) (word x.peer) p
  have ptr16 : m16.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m16,m15,m14,m13,m12,m11,go_other,advance_other,advance_known,sp,cursor,len,enterCounter_other,store_other,controls]
  have ok16 : c.readable (c.frame+8) 8 := .inl ⟨rfl,.inl (.inr (.inl rfl))⟩
  have read16 : loadWord p m16 (c.frame+8) = c.state := by
    exact pop1 e (Delta.same (prepSaved e saved a x xs) prep)
  let m17 := advanceRegister c.base 16 m16 .x10 (c.state)
  obtain ⟨h16,l17⟩ := l16.load (j:=17) (ptr:=c.frame) (a:=c.frame+8) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 8 .x10 id rfl ok16 (alignRead e ok16) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr16)) read16 put10 rfl (by decide) rfl
  have r16 : Recorded c (event c.base 16 (some (c.frame+8,8))) m16 m17 := by
    apply h16.recorded
    change event c.base 16 ((m16.regs.get? .x2).map (fun y => (y + (8#64),8))) = _
    rw [ptr16]; rfl
  have src17 : m17.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,m11,go_other,advance_other,advance_known,sp,cursor,len,enterCounter_other,store_other,controls]
  let m18 := advanceRegister c.base 17 m17 .x11 (c.input)
  have ex17 := Observed.RISCV64.execute_addi (prepared c.base 17 m17)
    (put (prepared c.base 17 m17) .x11 (c.input)) (.Regidx 2) (.Regidx 11) (40) (c.frame)
    (read_x2 _ _ ((prepare_read (by decide)).trans src17)) rfl
  obtain ⟨h17,l18⟩ := l17.writeReg (j:=18) e .x11 (c.input) rfl (by decide) rfl ex17
  have r17 : Recorded c (event c.base 17) m17 m18 := h17.recorded rfl

  obtain ⟨h18,stable⟩ := transferCounter e l18
  have r18 : Recorded c (event c.base 18) m18 (enterCounter c.base m18) := h18.recorded rfl
  refine ⟨_,r9 (r10 (r11 (r12 (r13 (r14 (r15 (r16 (r17 (r18 (.done _)))))))))),stable,read_put _ _ _,?_,?_,?_,?_,prep,?_⟩
  · rw [enterCounter,read_put_other _ _ _ _ (by decide),read_put,linkCounter]
  all_goals try rw [← fc]
  all_goals simp (disch := decide) only [m18,m17,m16,m15,m14,m13,m12,m11,go_other,advance_other,advance_known,sp,cursor,len,enterCounter_other,store_other,controls]

end Libp2p.ScoreRejected.RISCV64
