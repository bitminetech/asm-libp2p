import Proofs.AddFromListRISCV64Test
noncomputable section
namespace Libp2p.AddFromList.RISCV64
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


variable {m : Machine} {a : Word} {x : Entry} {xs : List Entry}

theorem samePeer (p : Mapping) (eq : t.mem = u.mem) (a : Word) : peer p t a = peer p u a := by
  unfold peer
  apply congrArg
  apply mapped_equal
  intro i hi
  exact congrArg (fun x : Option (BitVec 8) => x.getD 0) (by rw [eq])

structure Arguments (c : Call) (p : Mapping) (s u m : Machine) (a : Word)
    (x : Entry) (xs : List Entry) : Prop where
  stable : Stable p s u
  pc : u.regs.get? .PC = some (c.base-22640)
  link : u.regs.get? .x1 = some (c.base+76)
  sp : u.regs.get? .x2 = some c.frame
  state : u.regs.get? .x10 = some c.state
  input : u.regs.get? .x11 = some c.input
  mem : u.mem = (prepare (storeWord p) c.frame a x xs m).mem

theorem called (e : Boundary c p s) (h : Ready c p s t 5 m)
    (req : t.regs.get? .x11 = some c.request) (topic : x.topic = c.q.topic) (now : x.now = c.q.now)
    (ptr : t.regs.get? .x12 = some a) (count : t.regs.get? .x14 = some (word (x::xs).length))
    (bound : (x::xs).length ≤ 65535) (saved : Saved c p s m)
    (v : peer p m a = word x.peer) (ok : c.readable a 4) (align : a.toNat % 4 = 0) :
    ∃ u, Segment c.base c.caller t (invoke c a) u ∧ Arguments c p s u m a x xs := by
  obtain ⟨m6,r5,h6,cur,len,fc⟩ := test e h count
  have ne : word (x::xs).length ≠ 0 := by
    intro eq
    have z := congrArg BitVec.toNat eq
    simp [word] at z
    simp at bound
    omega
  rw [if_neg ne] at h6
  obtain ⟨l6,sp,mem⟩ := h6
  have cursor := cur.trans ptr

  have key := fc.trans req
  let m7 := advanceRegister c.base 6 m6 .x15 (word x.peer)
  obtain ⟨h6,l7⟩ := l6.load32 (j:=7) (ptr:=a) (a:=a) (word:=word x.peer) e
    (.Regidx 12) (.Regidx 15) 0 .x15 id rfl ok align (BitVec.add_zero _)
    (reg12 _ _ ((prepare_read (by decide)).trans cursor))
    ((samePeer p mem a).trans v) put15 rfl (by decide) rfl
  have r6 : Recorded c (event c.base 6 (some (a,4))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x12).map (fun y => (y + 0#64,4))) = _
    rw [cursor]; simp
  have src7 : m7.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m7,advance_other,advance_known,sp,cursor,len,store_other]
  let m8 := advanceRegister c.base 7 m7 .x12 (a+4)
  have ex7 := Observed.RISCV64.execute_addi (prepared c.base 7 m7)
    (put (prepared c.base 7 m7) .x12 (a+4)) (.Regidx 12) (.Regidx 12) (4) (a)
    (reg12 _ _ ((prepare_read (by decide)).trans src7)) rfl
  obtain ⟨h7,l8⟩ := l7.writeReg (j:=8) e .x12 (a+4) rfl (by decide) rfl ex7
  have r7 : Recorded c (event c.base 7) m7 m8 := h7.recorded rfl

  have dec : word (x::xs).length + sign_extend (m := 64) (-1#12) = word xs.length := by
    rw [List.length_cons,word,BitVec.ofNat_add,BitVec.add_assoc]
    exact BitVec.add_zero _
  have src8 : m8.regs.get? .x14 = some (word (x::xs).length) := by
    simp (disch := decide) only [m8,m7,advance_other,advance_known,sp,cursor,len,store_other]
  let m9 := advanceRegister c.base 8 m8 .x14 (word xs.length)
  have ex8 := Observed.RISCV64.execute_addi (prepared c.base 8 m8)
    (put (prepared c.base 8 m8) .x14 (word xs.length)) (.Regidx 14) (.Regidx 14) (-1#12) (word (x::xs).length)
    (reg14 _ _ ((prepare_read (by decide)).trans src8)) (by rw [dec];rfl)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x14 (word xs.length) rfl (by decide) rfl ex8
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  have ptr9 : m9.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m9,m8,m7,advance_other,advance_known,store_other,sp,cursor,len,key,enterMesh_other]
  have val9 : m9.regs.get? .x12 = some (a+4) := by
    simp (disch := decide) only [m9,m8,m7,advance_other,advance_known,store_other,sp,cursor,len,key,enterMesh_other]
  let m10 := storeAdvanced p c.base 9 m9 (c.frame+24) (a+4)
  obtain ⟨h9,l10⟩ := l9.store (j:=10) (word:=a+4) (ptr:=c.frame) (a:=c.frame+24) e
    (.Regidx 12) (.Regidx 2) 24 rfl (ok24 c) (alignWrite e (ok24 c)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr9))
    (reg12 _ _ ((prepare_read (by decide)).trans val9)) rfl
  have r9 : Recorded c (event c.base 9 (some (c.frame+24,8))) m9 m10 := by
    apply h9.recorded
    change event c.base 9 ((m9.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr9]; rfl
  have ptr10 : m10.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m10,m9,m8,m7,advance_other,advance_known,store_other,sp,cursor,len,key,enterMesh_other]
  have val10 : m10.regs.get? .x14 = some (word xs.length) := by
    simp (disch := decide) only [m10,m9,m8,m7,advance_other,advance_known,store_other,sp,cursor,len,key,enterMesh_other]
  let m11 := storeAdvanced p c.base 10 m10 (c.frame+32) (word xs.length)
  obtain ⟨h10,l11⟩ := l10.store (j:=11) (word:=word xs.length) (ptr:=c.frame) (a:=c.frame+32) e
    (.Regidx 14) (.Regidx 2) 32 rfl (ok32 c) (alignWrite e (ok32 c)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr10))
    (reg14 _ _ ((prepare_read (by decide)).trans val10)) rfl
  have r10 : Recorded c (event c.base 10 (some (c.frame+32,8))) m10 m11 := by
    apply h10.recorded
    change event c.base 10 ((m10.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr10]; rfl
  have ptr11 : m11.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,advance_other,advance_known,store_other,sp,cursor,len,key,enterMesh_other]
  have val11 : m11.regs.get? .x15 = some (word x.peer) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,advance_other,advance_known,store_other,sp,cursor,len,key,enterMesh_other]
  let m12 := storeAdvanced p c.base 11 m11 (c.frame+48) (word x.peer)
  obtain ⟨h11,l12⟩ := l11.store (j:=12) (word:=word x.peer) (ptr:=c.frame) (a:=c.frame+48) e
    (.Regidx 15) (.Regidx 2) 48 rfl (ok48 c) (alignWrite e (ok48 c)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr11))
    (reg15 _ _ ((prepare_read (by decide)).trans val11)) rfl
  have r11 : Recorded c (event c.base 11 (some (c.frame+48,8))) m11 m12 := by
    apply h11.recorded
    change event c.base 11 ((m11.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr11]; rfl

  have d9 := Delta.word e saved.delta (ok24 c) (wordOwned e (ok24 c)) (a+4)
  have d10 := Delta.word e d9 (ok32 c) (wordOwned e (ok32 c)) (word xs.length)
  have d11 := Delta.word e d10 (ok48 c) (wordOwned e (ok48 c)) (word x.peer)
  have eq9 : m10.mem = (storeWord p m (c.frame+24) (a+4)).mem :=
    storeEq mem _ _ p
  have eq10 := storeEq eq9 (c.frame+32) (word xs.length) p
  have eq11 := storeEq eq10 (c.frame+48) (word x.peer) p
  have ptr12 : m12.regs.get? .x11 = some c.request := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,advance_other,advance_known,store_other,sp,cursor,len,key,enterMesh_other]
  have ok12 : c.readable (c.request) 8 := .inl ⟨rfl,.inr (.inl rfl)⟩
  have read12 : loadWord p m12 (c.request) = word x.topic := by
    have d := protectRead e (Delta.same (u:=m12) d11 eq11) 0 (by decide)
    simp [word] at d
    rw [d,topic]; exact e.header.1
  let m13 := advanceRegister c.base 12 m12 .x13 (word x.topic)
  obtain ⟨h12,l13⟩ := l12.load (j:=13) (ptr:=c.request) (a:=c.request) (word:=word x.topic) e
    (.Regidx 11) (.Regidx 13) 0 .x13 id rfl ok12 (alignRead e ok12) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans ptr12))
    read12 put13 rfl (by decide) rfl
  have r12 : Recorded c (event c.base 12 (some (c.request,8))) m12 m13 := by
    apply h12.recorded
    change event c.base 12 ((m12.regs.get? .x11).map (fun y => (y + (0#64),8))) = _
    rw [ptr12]; simp
  have ptr13 : m13.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,advance_other,advance_known,store_other,sp,cursor,len,key,enterMesh_other]
  have val13 : m13.regs.get? .x13 = some (word x.topic) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,advance_other,advance_known,store_other,sp,cursor,len,key,enterMesh_other]
  let m14 := storeAdvanced p c.base 13 m13 (c.frame+56) (word x.topic)
  obtain ⟨h13,l14⟩ := l13.store (j:=14) (word:=word x.topic) (ptr:=c.frame) (a:=c.frame+56) e
    (.Regidx 13) (.Regidx 2) 56 rfl (ok56 c) (alignWrite e (ok56 c)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr13))
    (reg13 _ _ ((prepare_read (by decide)).trans val13)) rfl
  have r13 : Recorded c (event c.base 13 (some (c.frame+56,8))) m13 m14 := by
    apply h13.recorded
    change event c.base 13 ((m13.regs.get? .x2).map (fun y => (y + (56#64),8))) = _
    rw [ptr13]; rfl

  have d13 := Delta.word e d11 (ok56 c) (wordOwned e (ok56 c)) (word x.topic)
  have eq13 := storeEq eq11 (c.frame+56) (word x.topic) p
  have ptr14 : m14.regs.get? .x11 = some c.request := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,advance_other,advance_known,store_other,sp,cursor,len,key,enterMesh_other]
  have ok14 : c.readable (c.request+16) 8 := .inl ⟨rfl,.inr (.inr (.inr (rfl)))⟩
  have read14 : loadWord p m14 (c.request+16) = x.now := by
    rw [now]
    exact (protectRead e (Delta.same (u:=m14) d13 eq13) 16 (by decide)).trans e.header.2.2
  let m15 := advanceRegister c.base 14 m14 .x13 (x.now)
  obtain ⟨h14,l15⟩ := l14.load (j:=15) (ptr:=c.request) (a:=c.request+16) (word:=x.now) e
    (.Regidx 11) (.Regidx 13) 16 .x13 id rfl ok14 (alignRead e ok14) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr14))
    read14 put13 rfl (by decide) rfl
  have r14 : Recorded c (event c.base 14 (some (c.request+16,8))) m14 m15 := by
    apply h14.recorded
    change event c.base 14 ((m14.regs.get? .x11).map (fun y => (y + (16#64),8))) = _
    rw [ptr14]; rfl
  have ptr15 : m15.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,m9,m8,m7,advance_other,advance_known,store_other,sp,cursor,len,key,enterMesh_other]
  have val15 : m15.regs.get? .x13 = some (x.now) := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,m9,m8,m7,advance_other,advance_known,store_other,sp,cursor,len,key,enterMesh_other]
  let m16 := storeAdvanced p c.base 15 m15 (c.frame+64) (x.now)
  obtain ⟨h15,l16⟩ := l15.store (j:=16) (word:=x.now) (ptr:=c.frame) (a:=c.frame+64) e
    (.Regidx 13) (.Regidx 2) 64 rfl (ok64 c) (alignWrite e (ok64 c)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr15))
    (reg13 _ _ ((prepare_read (by decide)).trans val15)) rfl
  have r15 : Recorded c (event c.base 15 (some (c.frame+64,8))) m15 m16 := by
    apply h15.recorded
    change event c.base 15 ((m15.regs.get? .x2).map (fun y => (y + (64#64),8))) = _
    rw [ptr15]; rfl

  have prep : m16.mem = (prepare (storeWord p) c.frame a x xs m).mem :=
    storeEq eq13 (c.frame+64) x.now p
  have ptr16 : m16.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,advance_other,advance_known,store_other,sp,cursor,len,key,enterMesh_other]
  have ok16 : c.readable (c.frame+8) 8 := .inl ⟨rfl,.inl (ok8 c)⟩
  have read16 : loadWord p m16 (c.frame+8) = c.state := by
    rw [sameRead p prep]
    exact (savedRow e saved a x xs).1.state
  let m17 := advanceRegister c.base 16 m16 .x10 (c.state)
  obtain ⟨h16,l17⟩ := l16.load (j:=17) (ptr:=c.frame) (a:=c.frame+8) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 8 .x10 id rfl ok16 (alignRead e ok16) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr16))
    read16 put10 rfl (by decide) rfl
  have r16 : Recorded c (event c.base 16 (some (c.frame+8,8))) m16 m17 := by
    apply h16.recorded
    change event c.base 16 ((m16.regs.get? .x2).map (fun y => (y + (8#64),8))) = _
    rw [ptr16]; rfl
  have src17 : m17.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,advance_other,advance_known,store_other,sp,cursor,len,key,enterMesh_other]
  let m18 := advanceRegister c.base 17 m17 .x11 (c.input)
  have ex17 := Observed.RISCV64.execute_addi (prepared c.base 17 m17)
    (put (prepared c.base 17 m17) .x11 (c.input)) (.Regidx 2) (.Regidx 11) (48) (c.frame)
    (read_x2 _ _ ((prepare_read (by decide)).trans src17)) rfl
  obtain ⟨h17,l18⟩ := l17.writeReg (j:=18) e .x11 (c.input) rfl (by decide) rfl ex17
  have r17 : Recorded c (event c.base 17) m17 m18 := h17.recorded rfl

  obtain ⟨h18,stable⟩ := transferMesh e l18
  have r18 : Recorded c (event c.base 18) m18 (enterMesh c.base m18) := h18.recorded rfl
  refine ⟨_,r5 (r6 (r7 (r8 (r9 (r10 (r11 (r12 (r13 (r14 (r15 (r16 (r17 (r18 (.done _)))))))))))))),stable,read_put _ _ _,?_,?_,?_,?_,prep⟩
  · rw [enterMesh,read_put_other _ _ _ _ (by decide),read_put,linkMesh]
  all_goals simp (disch := decide) only [m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,advance_other,advance_known,store_other,sp,cursor,len,key,enterMesh_other]

end Libp2p.AddFromList.RISCV64
