import Proofs.GSAnnounceRISCV64Test
noncomputable section
namespace Libp2p.GSAnnounce.RISCV64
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

structure Arguments (c : Call) (p : Mapping) (s u m : Machine) (a : Word)
    (x : Entry) (xs : List Entry) : Prop where
  stable : Stable p s u
  pc : u.regs.get? .PC = some (c.base-6880)
  link : u.regs.get? .x1 = some (c.base+96)
  sp : u.regs.get? .x2 = some c.frame
  state : u.regs.get? .x10 = some (c.state+a)
  input : u.regs.get? .x11 = some c.input
  mem : u.mem = (prepare (storeWord p) c.frame a x xs m).mem

theorem called (e : Boundary c p s) (h : Ready c p s t 6 m)
    (req : t.regs.get? .x11 = some c.request) (topic : x.topic = c.q.topic) (sub : x.subscribe = c.q.subscribe)
    (flags : x.flags = c.q.flags)
    (ptr : t.regs.get? .x12 = some a) (count : t.regs.get? .x14 = some (word (x::xs).length))
    (bound : (x::xs).length ≤ 65535) (saved : Saved c p s m) :
    ∃ u, Segment c.base c.caller t (invoke c) u ∧ Arguments c p s u m a x xs := by
  obtain ⟨m7,r6,h7,cur,len,fc⟩ := test e h count
  have ne : word (x::xs).length ≠ 0 := by
    intro eq
    have z := congrArg BitVec.toNat eq
    simp [word] at z
    simp at bound
    omega
  rw [if_neg ne] at h7
  obtain ⟨l7,sp,mem⟩ := h7
  have cursor := cur.trans ptr

  have key := fc.trans req
  have ptr7 : m7.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  have val7 : m7.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  let m8 := storeAdvanced p c.base 7 m7 (c.frame+88) (a)
  obtain ⟨h7,l8⟩ := l7.store (j:=8) (word:=a) (ptr:=c.frame) (a:=c.frame+88) e
    (.Regidx 12) (.Regidx 2) 88 rfl (ok88 c) (alignWrite e (ok88 c)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr7))
    (reg12 _ _ ((prepare_read (by decide)).trans val7)) rfl
  have r7 : Recorded c (event c.base 7 (some (c.frame+88,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x2).map (fun y => (y + (88#64),8))) = _
    rw [ptr7]; rfl
  have eq7 := storeEq mem (c.frame+88) a p
  have d7 := Delta.word e saved.delta (ok88 c) (wordOwned e (ok88 c)) a
  have ptr8 : m8.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m8,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  have ok8 : c.readable (c.frame+8) 8  := ⟨rfl,.inl (ok8 c)⟩
  have read8 : loadWord p m8 (c.frame+8) = c.state := by
    have same : m8.mem = (storeWord p m (c.frame+88) a).mem := eq7
    rw [sameRead p same]
    exact (keepSlot (i:=8) (j:=88) e (by decide) (by decide) (by decide) (ok88 c) _).trans saved.state
  let m9 := advanceRegister c.base 8 m8 .x10 (c.state)
  obtain ⟨h8,l9⟩ := l8.load (j:=9) (ptr:=c.frame) (a:=c.frame+8) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 8 .x10 id rfl ok8 (alignRead e ok8) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr8))
    read8 put10 rfl (by decide) rfl
  have r8 : Recorded c (event c.base 8 (some (c.frame+8,8))) m8 m9 := by
    apply h8.recorded
    change event c.base 8 ((m8.regs.get? .x2).map (fun y => (y + (8#64),8))) = _
    rw [ptr8]; rfl
  have lhs9 : m9.regs.get? .x10 = some c.state := by
    simp (disch := decide) only [m9,m8,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  have rhs9 : m9.regs.get? .x12 = some a := by
    simp (disch := decide) only [m9,m8,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  have ex9 := Observed.RISCV64.execute_add (prepared c.base 9 m9) _ (.Regidx 12) (.Regidx 10) (.Regidx 10) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs9)) (reg12 _ _ ((prepare_read (by decide)).trans rhs9)) (put10 _ _)
  let m10 := advanceRegister c.base 9 m9 .x10 (c.state+a)
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x10 (c.state+a) rfl (by decide) rfl ex9
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
  have src10 : m10.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m10,m9,m8,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  let m11 := advanceRegister c.base 10 m10 .x12 (a+184)
  have ex10 := Observed.RISCV64.execute_addi (prepared c.base 10 m10)
    (put (prepared c.base 10 m10) .x12 (a+184)) (.Regidx 12) (.Regidx 12) (184) (a)
    (reg12 _ _ ((prepare_read (by decide)).trans src10)) rfl
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=11) e .x12 (a+184) rfl (by decide) rfl ex10
  have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl

  have dec : word (x::xs).length + sign_extend (m := 64) (-1#12) = word xs.length := by
    rw [List.length_cons,word,BitVec.ofNat_add,BitVec.add_assoc]
    exact BitVec.add_zero _
  have src11 : m11.regs.get? .x14 = some (word (x::xs).length) := by
    simp (disch := decide) only [m11,m10,m9,m8,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  let m12 := advanceRegister c.base 11 m11 .x14 (word xs.length)
  have ex11 := Observed.RISCV64.execute_addi (prepared c.base 11 m11)
    (put (prepared c.base 11 m11) .x14 (word xs.length)) (.Regidx 14) (.Regidx 14) (-1#12) (word (x::xs).length)
    (reg14 _ _ ((prepare_read (by decide)).trans src11)) (by rw [dec];rfl)
  obtain ⟨h11,l12⟩ := l11.writeReg (j:=12) e .x14 (word xs.length) rfl (by decide) rfl ex11
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  have ptr12 : m12.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  have val12 : m12.regs.get? .x12 = some (a+184) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  let m13 := storeAdvanced p c.base 12 m12 (c.frame+24) (a+184)
  obtain ⟨h12,l13⟩ := l12.store (j:=13) (word:=a+184) (ptr:=c.frame) (a:=c.frame+24) e
    (.Regidx 12) (.Regidx 2) 24 rfl (ok24 c) (alignWrite e (ok24 c)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr12))
    (reg12 _ _ ((prepare_read (by decide)).trans val12)) rfl
  have r12 : Recorded c (event c.base 12 (some (c.frame+24,8))) m12 m13 := by
    apply h12.recorded
    change event c.base 12 ((m12.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr12]; rfl
  have eq12 := storeEq eq7 (c.frame+24) (a+184) p
  have d12 := Delta.word e d7 (ok24 c) (wordOwned e (ok24 c)) (a+184)
  have ptr13 : m13.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  have val13 : m13.regs.get? .x14 = some (word xs.length) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  let m14 := storeAdvanced p c.base 13 m13 (c.frame+32) (word xs.length)
  obtain ⟨h13,l14⟩ := l13.store (j:=14) (word:=word xs.length) (ptr:=c.frame) (a:=c.frame+32) e
    (.Regidx 14) (.Regidx 2) 32 rfl (ok32 c) (alignWrite e (ok32 c)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr13))
    (reg14 _ _ ((prepare_read (by decide)).trans val13)) rfl
  have r13 : Recorded c (event c.base 13 (some (c.frame+32,8))) m13 m14 := by
    apply h13.recorded
    change event c.base 13 ((m13.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr13]; rfl
  have eq13 := storeEq eq12 (c.frame+32) (word xs.length) p
  have d13 := Delta.word e d12 (ok32 c) (wordOwned e (ok32 c)) (word xs.length)
  have ptr14 : m14.regs.get? .x11 = some c.request := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  have ok14 : c.readable (c.request+16) 8  := ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩
  have read14 : loadWord p m14 (c.request+16) = x.topic := by
    have d := protectRead e (Delta.same (u:=m14) d13 eq13) 16 (by decide)
    apply d.trans
    simpa only [topic,sub,flags,GSSendSub.inner,GSSendSub.wants,GSSendSub.sends] using e.header.2.2.1
  let m15 := advanceRegister c.base 14 m14 .x13 (x.topic)
  obtain ⟨h14,l15⟩ := l14.load (j:=15) (ptr:=c.request) (a:=c.request+16) (word:=x.topic) e
    (.Regidx 11) (.Regidx 13) 16 .x13 id rfl ok14 (alignRead e ok14) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr14))
    read14 put13 rfl (by decide) rfl
  have r14 : Recorded c (event c.base 14 (some (c.request+16,8))) m14 m15 := by
    apply h14.recorded
    change event c.base 14 ((m14.regs.get? .x11).map (fun y => (y + (16#64),8))) = _
    rw [ptr14]; rfl
  have ptr15 : m15.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,m9,m8,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  have val15 : m15.regs.get? .x13 = some (x.topic) := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,m9,m8,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  let m16 := storeAdvanced p c.base 15 m15 (c.frame+96) (x.topic)
  obtain ⟨h15,l16⟩ := l15.store (j:=16) (word:=x.topic) (ptr:=c.frame) (a:=c.frame+96) e
    (.Regidx 13) (.Regidx 2) 96 rfl (ok96 c) (alignWrite e (ok96 c)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr15))
    (reg13 _ _ ((prepare_read (by decide)).trans val15)) rfl
  have r15 : Recorded c (event c.base 15 (some (c.frame+96,8))) m15 m16 := by
    apply h15.recorded
    change event c.base 15 ((m15.regs.get? .x2).map (fun y => (y + (96#64),8))) = _
    rw [ptr15]; rfl
  have eq15 := storeEq eq13 (c.frame+96) (x.topic) p
  have d15 := Delta.word e d13 (ok96 c) (wordOwned e (ok96 c)) (x.topic)
  have ptr16 : m16.regs.get? .x11 = some c.request := by
    simp (disch := decide) only [m16,m15,m14,m13,m12,m11,m10,m9,m8,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  have ok16 : c.readable (c.request+24) 8  := ⟨rfl,.inr (.inr (.inr (.inr (.inl rfl))))⟩
  have read16 : loadWord p m16 (c.request+24) = GSSendSub.inner x := by
    have d := protectRead e (Delta.same (u:=m16) d15 eq15) 24 (by decide)
    apply d.trans
    simpa only [topic,sub,flags,GSSendSub.inner,GSSendSub.wants,GSSendSub.sends] using e.header.2.2.2.1
  let m17 := advanceRegister c.base 16 m16 .x13 (GSSendSub.inner x)
  obtain ⟨h16,l17⟩ := l16.load (j:=17) (ptr:=c.request) (a:=c.request+24) (word:=GSSendSub.inner x) e
    (.Regidx 11) (.Regidx 13) 24 .x13 id rfl ok16 (alignRead e ok16) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr16))
    read16 put13 rfl (by decide) rfl
  have r16 : Recorded c (event c.base 16 (some (c.request+24,8))) m16 m17 := by
    apply h16.recorded
    change event c.base 16 ((m16.regs.get? .x11).map (fun y => (y + (24#64),8))) = _
    rw [ptr16]; rfl
  have ptr17 : m17.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  have val17 : m17.regs.get? .x13 = some (GSSendSub.inner x) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  let m18 := storeAdvanced p c.base 17 m17 (c.frame+104) (GSSendSub.inner x)
  obtain ⟨h17,l18⟩ := l17.store (j:=18) (word:=GSSendSub.inner x) (ptr:=c.frame) (a:=c.frame+104) e
    (.Regidx 13) (.Regidx 2) 104 rfl (ok104 c) (alignWrite e (ok104 c)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr17))
    (reg13 _ _ ((prepare_read (by decide)).trans val17)) rfl
  have r17 : Recorded c (event c.base 17 (some (c.frame+104,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x2).map (fun y => (y + (104#64),8))) = _
    rw [ptr17]; rfl
  have eq17 := storeEq eq15 (c.frame+104) (GSSendSub.inner x) p
  have d17 := Delta.word e d15 (ok104 c) (wordOwned e (ok104 c)) (GSSendSub.inner x)
  have ptr18 : m18.regs.get? .x11 = some c.request := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  have ok18 : c.readable (c.request+32) 8  := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inl rfl)))))⟩
  have read18 : loadWord p m18 (c.request+32) = GSSendSub.flag (GSSendSub.wants x) := by
    have d := protectRead e (Delta.same (u:=m18) d17 eq17) 32 (by decide)
    apply d.trans
    simpa only [topic,sub,flags,GSSendSub.inner,GSSendSub.wants,GSSendSub.sends] using e.header.2.2.2.2.1
  let m19 := advanceRegister c.base 18 m18 .x13 (GSSendSub.flag (GSSendSub.wants x))
  obtain ⟨h18,l19⟩ := l18.load (j:=19) (ptr:=c.request) (a:=c.request+32) (word:=GSSendSub.flag (GSSendSub.wants x)) e
    (.Regidx 11) (.Regidx 13) 32 .x13 id rfl ok18 (alignRead e ok18) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr18))
    read18 put13 rfl (by decide) rfl
  have r18 : Recorded c (event c.base 18 (some (c.request+32,8))) m18 m19 := by
    apply h18.recorded
    change event c.base 18 ((m18.regs.get? .x11).map (fun y => (y + (32#64),8))) = _
    rw [ptr18]; rfl
  have ptr19 : m19.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  have val19 : m19.regs.get? .x13 = some (GSSendSub.flag (GSSendSub.wants x)) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  let m20 := storeAdvanced p c.base 19 m19 (c.frame+112) (GSSendSub.flag (GSSendSub.wants x))
  obtain ⟨h19,l20⟩ := l19.store (j:=20) (word:=GSSendSub.flag (GSSendSub.wants x)) (ptr:=c.frame) (a:=c.frame+112) e
    (.Regidx 13) (.Regidx 2) 112 rfl (ok112 c) (alignWrite e (ok112 c)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr19))
    (reg13 _ _ ((prepare_read (by decide)).trans val19)) rfl
  have r19 : Recorded c (event c.base 19 (some (c.frame+112,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x2).map (fun y => (y + (112#64),8))) = _
    rw [ptr19]; rfl
  have eq19 := storeEq eq17 (c.frame+112) (GSSendSub.flag (GSSendSub.wants x)) p
  have d19 := Delta.word e d17 (ok112 c) (wordOwned e (ok112 c)) (GSSendSub.flag (GSSendSub.wants x))
  have ptr20 : m20.regs.get? .x11 = some c.request := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  have ok20 : c.readable (c.request+40) 8  := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (rfl))))))⟩
  have read20 : loadWord p m20 (c.request+40) = GSSendSub.flag (GSSendSub.sends x) := by
    have d := protectRead e (Delta.same (u:=m20) d19 eq19) 40 (by decide)
    apply d.trans
    simpa only [topic,sub,flags,GSSendSub.inner,GSSendSub.wants,GSSendSub.sends] using e.header.2.2.2.2.2
  let m21 := advanceRegister c.base 20 m20 .x13 (GSSendSub.flag (GSSendSub.sends x))
  obtain ⟨h20,l21⟩ := l20.load (j:=21) (ptr:=c.request) (a:=c.request+40) (word:=GSSendSub.flag (GSSendSub.sends x)) e
    (.Regidx 11) (.Regidx 13) 40 .x13 id rfl ok20 (alignRead e ok20) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr20))
    read20 put13 rfl (by decide) rfl
  have r20 : Recorded c (event c.base 20 (some (c.request+40,8))) m20 m21 := by
    apply h20.recorded
    change event c.base 20 ((m20.regs.get? .x11).map (fun y => (y + (40#64),8))) = _
    rw [ptr20]; rfl
  have ptr21 : m21.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  have val21 : m21.regs.get? .x13 = some (GSSendSub.flag (GSSendSub.sends x)) := by
    simp (disch := decide) only [m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  let m22 := storeAdvanced p c.base 21 m21 (c.frame+120) (GSSendSub.flag (GSSendSub.sends x))
  obtain ⟨h21,l22⟩ := l21.store (j:=22) (word:=GSSendSub.flag (GSSendSub.sends x)) (ptr:=c.frame) (a:=c.frame+120) e
    (.Regidx 13) (.Regidx 2) 120 rfl (ok120 c) (alignWrite e (ok120 c)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr21))
    (reg13 _ _ ((prepare_read (by decide)).trans val21)) rfl
  have r21 : Recorded c (event c.base 21 (some (c.frame+120,8))) m21 m22 := by
    apply h21.recorded
    change event c.base 21 ((m21.regs.get? .x2).map (fun y => (y + (120#64),8))) = _
    rw [ptr21]; rfl
  have eq21 := storeEq eq19 (c.frame+120) (GSSendSub.flag (GSSendSub.sends x)) p
  have src22 : m22.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  let m23 := advanceRegister c.base 22 m22 .x11 (c.input)
  have ex22 := Observed.RISCV64.execute_addi (prepared c.base 22 m22)
    (put (prepared c.base 22 m22) .x11 (c.input)) (.Regidx 2) (.Regidx 11) (48) (c.frame)
    (read_x2 _ _ ((prepare_read (by decide)).trans src22)) rfl
  obtain ⟨h22,l23⟩ := l22.writeReg (j:=23) e .x11 (c.input) rfl (by decide) rfl ex22
  have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl

  obtain ⟨h23,stable⟩ := transferCheck e l23
  have r23 : Recorded c (event c.base 23) m23 (enterCheck c.base m23) := h23.recorded rfl
  refine ⟨_,r6 (r7 (r8 (r9 (r10 (r11 (r12 (r13 (r14 (r15 (r16 (r17 (r18 (r19 (r20 (r21 (r22 (r23 (.done _)))))))))))))))))),stable,read_put _ _ _,?_,?_,?_,?_,eq21⟩
  · rw [enterCheck,read_put_other _ _ _ _ (by decide),read_put,linkCheck]
  all_goals simp (disch := decide) only [m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]

end Libp2p.GSAnnounce.RISCV64
