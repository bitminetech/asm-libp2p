import Proofs.GossipOutReadyRISCV64Test
import Proofs.GossipOutReadyRISCV64Enter
noncomputable section
namespace Libp2p.GossipOutReady.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {m : Machine} {a : Word} {x : Entry} {xs : List Entry}

theorem called (e : Boundary c p s) (h : Ready c p s t 18 m)
    (req : t.regs.get? .x11 = some c.request)
    (ptr : t.regs.get? .x12 = some a) (count : t.regs.get? .x14 = some (word (x::xs).length))
    (bound : (x::xs).length ≤ 4096) (saved : Saved c p s m)
    (hx : x ∈ c.q.rows) (topic : x.sub.topic = a) (span : a.toNat+16 ≤ c.q.size)
    (used : loadWord p m (c.state+a) = GSSendSub.flag x.used)
    (flags : loadWord p m (c.state+a+8) = x.sub.flags) :
    ∃ u, Segment c.base c.caller t (invoke c a) u ∧
      Ready c p s u (if decision x = 0 then 43 else 40) (checked c p a x xs m) := by
  obtain ⟨peer,sub,_⟩ := e.valid.slots x hx
  obtain ⟨m19,r18,h19,cur,len,fc⟩ := test e h count
  have ne : word (x::xs).length ≠ 0 := by
    intro eq
    have z := congrArg BitVec.toNat eq
    simp [word] at z
    simp at bound
    omega
  rw [if_neg ne] at h19
  obtain ⟨l19,sp,mem⟩ := h19
  have cursor := cur.trans ptr

  have key := fc.trans req
  have ptr19 : m19.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  have val19 : m19.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  let m20 := storeAdvanced p c.base 19 m19 (c.frame+96) (a)
  obtain ⟨h19,l20⟩ := l19.store (j:=20) (word:=a) (ptr:=c.frame) (a:=c.frame+96) e
    (.Regidx 12) (.Regidx 2) 96 rfl (ok96 c) (alignWrite e (ok96 c)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr19))
    (reg12 _ _ ((prepare_read (by decide)).trans val19)) rfl
  have r19 : Recorded c (event c.base 19 (some (c.frame+96,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x2).map (fun y => (y + (96#64),8))) = _
    rw [ptr19]; rfl
  have eq19 := storeEq mem (c.frame+96) a p
  have d19 := Delta.word e saved.delta (ok96 c) (wordOwned e (ok96 c)) a
  have ptr20 : m20.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m20,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  have ok20 : c.readable (c.frame+8) 8  := ⟨rfl,.inl (ok8 c)⟩
  have read20 : loadWord p m20 (c.frame+8) = c.state := by
    have same : m20.mem = (storeWord p m (c.frame+96) a).mem := eq19
    rw [sameRead p same]
    exact (keepSlot (i:=8) (j:=96) e (by decide) (by decide) (by decide) (ok96 c) _).trans saved.state
  let m21 := advanceRegister c.base 20 m20 .x10 (c.state)
  obtain ⟨h20,l21⟩ := l20.load (j:=21) (ptr:=c.frame) (a:=c.frame+8) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 8 .x10 id rfl ok20 (alignRead e ok20) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr20))
    read20 put10 rfl (by decide) rfl
  have r20 : Recorded c (event c.base 20 (some (c.frame+8,8))) m20 m21 := by
    apply h20.recorded
    change event c.base 20 ((m20.regs.get? .x2).map (fun y => (y + (8#64),8))) = _
    rw [ptr20]; rfl
  have lhs21 : m21.regs.get? .x10 = some c.state := by
    simp (disch := decide) only [m21,m20,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  have rhs21 : m21.regs.get? .x12 = some a := by
    simp (disch := decide) only [m21,m20,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  have ex21 := Observed.RISCV64.execute_add (prepared c.base 21 m21) _ (.Regidx 12) (.Regidx 10) (.Regidx 10) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs21)) (reg12 _ _ ((prepare_read (by decide)).trans rhs21)) (put10 _ _)
  let m22 := advanceRegister c.base 21 m21 .x10 (c.state+a)
  obtain ⟨h21,l22⟩ := l21.writeReg (j:=22) e .x10 (c.state+a) rfl (by decide) rfl ex21
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  have src22 : m22.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m22,m21,m20,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  let m23 := advanceRegister c.base 22 m22 .x12 (a+456)
  have ex22 := Observed.RISCV64.execute_addi (prepared c.base 22 m22)
    (put (prepared c.base 22 m22) .x12 (a+456)) (.Regidx 12) (.Regidx 12) (456) (a)
    (reg12 _ _ ((prepare_read (by decide)).trans src22)) rfl
  obtain ⟨h22,l23⟩ := l22.writeReg (j:=23) e .x12 (a+456) rfl (by decide) rfl ex22
  have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl

  have dec : word (x::xs).length + sign_extend (m := 64) (-1#12) = word xs.length := by
    rw [List.length_cons,word,BitVec.ofNat_add,BitVec.add_assoc]
    exact BitVec.add_zero _
  have src23 : m23.regs.get? .x14 = some (word (x::xs).length) := by
    simp (disch := decide) only [m23,m22,m21,m20,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  let m24 := advanceRegister c.base 23 m23 .x14 (word xs.length)
  have ex23 := Observed.RISCV64.execute_addi (prepared c.base 23 m23)
    (put (prepared c.base 23 m23) .x14 (word xs.length)) (.Regidx 14) (.Regidx 14) (-1#12) (word (x::xs).length)
    (reg14 _ _ ((prepare_read (by decide)).trans src23)) (by rw [dec];rfl)
  obtain ⟨h23,l24⟩ := l23.writeReg (j:=24) e .x14 (word xs.length) rfl (by decide) rfl ex23
  have r23 : Recorded c (event c.base 23) m23 m24 := h23.recorded rfl
  have ptr24 : m24.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  have val24 : m24.regs.get? .x12 = some (a+456) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  let m25 := storeAdvanced p c.base 24 m24 (c.frame+24) (a+456)
  obtain ⟨h24,l25⟩ := l24.store (j:=25) (word:=a+456) (ptr:=c.frame) (a:=c.frame+24) e
    (.Regidx 12) (.Regidx 2) 24 rfl (ok24 c) (alignWrite e (ok24 c)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr24))
    (reg12 _ _ ((prepare_read (by decide)).trans val24)) rfl
  have r24 : Recorded c (event c.base 24 (some (c.frame+24,8))) m24 m25 := by
    apply h24.recorded
    change event c.base 24 ((m24.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr24]; rfl
  have eq24 := storeEq eq19 (c.frame+24) (a+456) p
  have d24 := Delta.word e d19 (ok24 c) (wordOwned e (ok24 c)) (a+456)
  have ptr25 : m25.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,m20,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  have val25 : m25.regs.get? .x14 = some (word xs.length) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,m20,advance_other,advance_known,store_other,sp,cursor,len,key,enterCheck_other]
  let m26 := storeAdvanced p c.base 25 m25 (c.frame+32) (word xs.length)
  obtain ⟨h25,l26⟩ := l25.store (j:=26) (word:=word xs.length) (ptr:=c.frame) (a:=c.frame+32) e
    (.Regidx 14) (.Regidx 2) 32 rfl (ok32 c) (alignWrite e (ok32 c)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr25))
    (reg14 _ _ ((prepare_read (by decide)).trans val25)) rfl
  have r25 : Recorded c (event c.base 25 (some (c.frame+32,8))) m25 m26 := by
    apply h25.recorded
    change event c.base 25 ((m25.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr25]; rfl
  have eq25 := storeEq eq24 (c.frame+32) (word xs.length) p
  have d25 := Delta.word e d24 (ok32 c) (wordOwned e (ok32 c)) (word xs.length)
  have ptr26 : m26.regs.get? .x11 = some c.request := by
    simp (disch := decide) only [m26,m25,m24,m23,m22,m21,m20,advance_other,advance_known,store_other,sp,cursor,len,key]
  have ok26 : c.readable (c.request+16) 8  := ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩
  have read26 : loadWord p m26 (c.request+16) = word x.sub.push.peer := by
    have eq : m26.mem = (storeWord p (storeWord p (storeWord p m (c.frame+96) a)
      (c.frame+24) (a+456)) (c.frame+32) (word xs.length)).mem := eq25
    rw [sameRead p eq]
    exact (protectRead e d25 16 (by decide)).trans (e.header.2.2.1.trans peer.symm)
  let m27 := advanceRegister c.base 26 m26 .x13 (word x.sub.push.peer)
  obtain ⟨h26,l27⟩ := l26.load (j:=27) (ptr:=c.request) (a:=c.request+16) (word:=word x.sub.push.peer) e
    (.Regidx 11) (.Regidx 13) 16 .x13 id rfl ok26 (alignRead e ok26) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr26))
    read26 put13 rfl (by decide) rfl
  have r26 : Recorded c (event c.base 26 (some (c.request+16,8))) m26 m27 := by
    apply h26.recorded
    change event c.base 26 ((m26.regs.get? .x11).map (fun y => (y + (16#64),8))) = _
    rw [ptr26]; rfl
  have ptr27 : m27.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,m20,advance_other,advance_known,store_other,sp,cursor,len,key]
  have val27 : m27.regs.get? .x13 = some (word x.sub.push.peer) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,m20,advance_other,advance_known,store_other,sp,cursor,len,key]
  let m28 := storeAdvanced p c.base 27 m27 (c.frame+88) (word x.sub.push.peer)
  obtain ⟨h27,l28⟩ := l27.store (j:=28) (word:=word x.sub.push.peer) (ptr:=c.frame) (a:=c.frame+88) e
    (.Regidx 13) (.Regidx 2) 88 rfl (ok88 c) (alignWrite e (ok88 c)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr27))
    (reg13 _ _ ((prepare_read (by decide)).trans val27)) rfl
  have r27 : Recorded c (event c.base 27 (some (c.frame+88,8))) m27 m28 := by
    apply h27.recorded
    change event c.base 27 ((m27.regs.get? .x2).map (fun y => (y + (88#64),8))) = _
    rw [ptr27]; rfl
  have eq27 := storeEq eq25 (c.frame+88) (word x.sub.push.peer) p
  have ex28 := Observed.RISCV64.execute_addi (prepared c.base 28 m28) _
    (.Regidx 0) (.Regidx 13) (1) (0) rfl (put13 _ _)
  let m29 := advanceRegister c.base 28 m28 .x13 1
  obtain ⟨h28,l29⟩ := l28.writeReg (j:=29) e .x13 1 rfl (by decide) rfl ex28
  have r28 : Recorded c (event c.base 28) m28 m29 := h28.recorded rfl
  have ptr29 : m29.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,advance_other,advance_known,store_other,sp,cursor,len,key]
  have val29 : m29.regs.get? .x13 = some (1) := by
    simp (disch := decide) only [m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,advance_other,advance_known,store_other,sp,cursor,len,key]
  let m30 := storeAdvanced p c.base 29 m29 (c.frame+104) (1)
  obtain ⟨h29,l30⟩ := l29.store (j:=30) (word:=1) (ptr:=c.frame) (a:=c.frame+104) e
    (.Regidx 13) (.Regidx 2) 104 rfl (ok104 c) (alignWrite e (ok104 c)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr29))
    (reg13 _ _ ((prepare_read (by decide)).trans val29)) rfl
  have r29 : Recorded c (event c.base 29 (some (c.frame+104,8))) m29 m30 := by
    apply h29.recorded
    change event c.base 29 ((m29.regs.get? .x2).map (fun y => (y + (104#64),8))) = _
    rw [ptr29]; rfl
  let n := storeWord p (storeWord p (storeWord p (storeWord p (storeWord p m (c.frame+96) a)
    (c.frame+24) (a+456)) (c.frame+32) (word xs.length)) (c.frame+88) (word x.sub.push.peer))
    (c.frame+104) 1
  have eq29 : m30.mem = n.mem := storeEq eq27 (c.frame+104) 1 p
  have da := localStore (i:=96) e (by decide) (ok96 c) (Delta.refl p c.localMem.Contains m) a
  have db := localStore (i:=24) e (by decide) (ok24 c) da (a+456)
  have dc := localStore (i:=32) e (by decide) (ok32 c) db (word xs.length)
  have dd := localStore (i:=88) e (by decide) (ok88 c) dc (word x.sub.push.peer)
  have de : Delta p c.localMem.Contains m n := localStore (i:=104) e (by decide) (ok104 c) dd 1
  have ptr30 : m30.regs.get? .x10 = some (c.state+a) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,advance_other,advance_known,store_other,sp,cursor,len,key]
  have ok30 : c.readable (c.state+a) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (⟨x,hx,.inl (by rw [topic])⟩))))))⟩
  have read30 : loadWord p m30 (c.state+a) = GSSendSub.flag x.used := by
    rw [sameRead p eq29]; exact (readData e de a (by omega)).trans used
  let m31 := advanceRegister c.base 30 m30 .x15 (GSSendSub.flag x.used)
  obtain ⟨h30,l31⟩ := l30.load (j:=31) (ptr:=c.state+a) (a:=c.state+a) (word:=GSSendSub.flag x.used) e
    (.Regidx 10) (.Regidx 15) 0 .x15 id rfl ok30 (alignRead e ok30) (BitVec.add_zero _)
    (reg10 _ _ ((prepare_read (by decide)).trans ptr30))
    read30 put15 rfl (by decide) rfl
  have r30 : Recorded c (event c.base 30 (some (c.state+a,8))) m30 m31 := by
    apply h30.recorded
    change event c.base 30 ((m30.regs.get? .x10).map (fun y => (y + (0#64),8))) = _
    rw [ptr30]; simp
  have ptr31 : m31.regs.get? .x10 = some (c.state+a) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,advance_other,advance_known,store_other,sp,cursor,len,key]
  have ok31 : c.readable (c.state+a+8) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (⟨x,hx,.inr (by rw [topic])⟩))))))⟩
  have read31 : loadWord p m31 (c.state+a+8) = x.sub.flags := by
    have eq : m31.mem = n.mem := eq29
    rw [sameRead p eq]
    have z := readData e de (a+8) (by bv_omega)
    rw [← BitVec.add_assoc] at z
    exact z.trans flags
  let m32 := advanceRegister c.base 31 m31 .x16 (x.sub.flags)
  obtain ⟨h31,l32⟩ := l31.load (j:=32) (ptr:=c.state+a) (a:=c.state+a+8) (word:=x.sub.flags) e
    (.Regidx 10) (.Regidx 16) 8 .x16 id rfl ok31 (alignRead e ok31) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr31))
    read31 put16 rfl (by decide) rfl
  have r31 : Recorded c (event c.base 31 (some (c.state+a+8,8))) m31 m32 := by
    apply h31.recorded
    change event c.base 31 ((m31.regs.get? .x10).map (fun y => (y + (8#64),8))) = _
    rw [ptr31]; rfl
  have src32 : m32.regs.get? .x16 = some x.sub.flags := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,advance_other,advance_known,store_other,sp,cursor,len,key]
  have ex32 := execute_srli2 (prepared c.base 32 m32) _ (.Regidx 16) (.Regidx 17) _
    (reg16 _ _ ((prepare_read (by decide)).trans src32)) (put17 _ _)
  let m33 := advanceRegister c.base 32 m32 .x17 (x.sub.flags >>> (2 : Nat))
  obtain ⟨h32,l33⟩ := l32.writeReg (j:=33) e .x17 (x.sub.flags >>> (2 : Nat)) rfl (by decide) rfl ex32
  have r32 : Recorded c (event c.base 32) m32 m33 := h32.recorded rfl
  have lhs33 : m33.regs.get? .x17 = some ((x.sub.flags >>> (2 : Nat))) := by
    simp (disch := decide) only [m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,advance_other,advance_known,store_other,sp,cursor,len,key]
  have rhs33 : m33.regs.get? .x13 = some (1) := by
    simp (disch := decide) only [m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,advance_other,advance_known,store_other,sp,cursor,len,key]
  have ex33 := execute_and (prepared c.base 33 m33) _ (.Regidx 13) (.Regidx 17) (.Regidx 17) _ _
    (reg17 _ _ ((prepare_read (by decide)).trans lhs33)) (reg13 _ _ ((prepare_read (by decide)).trans rhs33)) (put17 _ _)
  have bit32 : (x.sub.flags >>> (2 : Nat)) &&& 1 = GSSendSub.flag (GSSendSub.wants x.sub) := by
    rw [bit,GSSendSub.wants,sub]; rfl
  rw [bit32] at ex33
  let m34 := advanceRegister c.base 33 m33 .x17 (GSSendSub.flag (GSSendSub.wants x.sub))
  obtain ⟨h33,l34⟩ := l33.writeReg (j:=34) e .x17 (GSSendSub.flag (GSSendSub.wants x.sub)) rfl (by decide) rfl ex33
  have r33 : Recorded c (event c.base 33) m33 m34 := h33.recorded rfl
  have ptr34 : m34.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,advance_other,advance_known,store_other,sp,cursor,len,key]
  have val34 : m34.regs.get? .x17 = some (GSSendSub.flag (GSSendSub.wants x.sub)) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,advance_other,advance_known,store_other,sp,cursor,len,key]
  let m35 := storeAdvanced p c.base 34 m34 (c.frame+112) (GSSendSub.flag (GSSendSub.wants x.sub))
  obtain ⟨h34,l35⟩ := l34.store (j:=35) (word:=GSSendSub.flag (GSSendSub.wants x.sub)) (ptr:=c.frame) (a:=c.frame+112) e
    (.Regidx 17) (.Regidx 2) 112 rfl (ok112 c) (alignWrite e (ok112 c)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr34))
    (reg17 _ _ ((prepare_read (by decide)).trans val34)) rfl
  have r34 : Recorded c (event c.base 34 (some (c.frame+112,8))) m34 m35 := by
    apply h34.recorded
    change event c.base 34 ((m34.regs.get? .x2).map (fun y => (y + (112#64),8))) = _
    rw [ptr34]; rfl
  have eq34 := storeEq eq29 (c.frame+112) (GSSendSub.flag (GSSendSub.wants x.sub)) p
  have src35 : m35.regs.get? .x16 = some x.sub.flags := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,advance_other,advance_known,store_other,sp,cursor,len,key]
  have ex35 := execute_srli3 (prepared c.base 35 m35) _ (.Regidx 16) (.Regidx 17) _
    (reg16 _ _ ((prepare_read (by decide)).trans src35)) (put17 _ _)
  let m36 := advanceRegister c.base 35 m35 .x17 (x.sub.flags >>> (3 : Nat))
  obtain ⟨h35,l36⟩ := l35.writeReg (j:=36) e .x17 (x.sub.flags >>> (3 : Nat)) rfl (by decide) rfl ex35
  have r35 : Recorded c (event c.base 35) m35 m36 := h35.recorded rfl
  have lhs36 : m36.regs.get? .x17 = some ((x.sub.flags >>> (3 : Nat))) := by
    simp (disch := decide) only [m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,advance_other,advance_known,store_other,sp,cursor,len,key]
  have rhs36 : m36.regs.get? .x13 = some (1) := by
    simp (disch := decide) only [m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,advance_other,advance_known,store_other,sp,cursor,len,key]
  have ex36 := execute_and (prepared c.base 36 m36) _ (.Regidx 13) (.Regidx 17) (.Regidx 17) _ _
    (reg17 _ _ ((prepare_read (by decide)).trans lhs36)) (reg13 _ _ ((prepare_read (by decide)).trans rhs36)) (put17 _ _)
  have bit35 : (x.sub.flags >>> (3 : Nat)) &&& 1 = GSSendSub.flag (GSSendSub.sends x.sub) := by
    rw [bit,GSSendSub.sends,sub]; rfl
  rw [bit35] at ex36
  let m37 := advanceRegister c.base 36 m36 .x17 (GSSendSub.flag (GSSendSub.sends x.sub))
  obtain ⟨h36,l37⟩ := l36.writeReg (j:=37) e .x17 (GSSendSub.flag (GSSendSub.sends x.sub)) rfl (by decide) rfl ex36
  have r36 : Recorded c (event c.base 36) m36 m37 := h36.recorded rfl
  have ptr37 : m37.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,advance_other,advance_known,store_other,sp,cursor,len,key]
  have val37 : m37.regs.get? .x17 = some (GSSendSub.flag (GSSendSub.sends x.sub)) := by
    simp (disch := decide) only [m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,advance_other,advance_known,store_other,sp,cursor,len,key]
  let m38 := storeAdvanced p c.base 37 m37 (c.frame+120) (GSSendSub.flag (GSSendSub.sends x.sub))
  obtain ⟨h37,l38⟩ := l37.store (j:=38) (word:=GSSendSub.flag (GSSendSub.sends x.sub)) (ptr:=c.frame) (a:=c.frame+120) e
    (.Regidx 17) (.Regidx 2) 120 rfl (ok120 c) (alignWrite e (ok120 c)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr37))
    (reg17 _ _ ((prepare_read (by decide)).trans val37)) rfl
  have r37 : Recorded c (event c.base 37 (some (c.frame+120,8))) m37 m38 := by
    apply h37.recorded
    change event c.base 37 ((m37.regs.get? .x2).map (fun y => (y + (120#64),8))) = _
    rw [ptr37]; rfl
  have eq37 := storeEq eq34 (c.frame+120) (GSSendSub.flag (GSSendSub.sends x.sub)) p
  have lhs38 : m38.regs.get? .x15 = some (GSSendSub.flag x.used) := by
    simp (disch := decide) only [m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,advance_other,advance_known,store_other,sp,cursor,len,key]
  have rhs38 : m38.regs.get? .x16 = some (x.sub.flags) := by
    simp (disch := decide) only [m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,advance_other,advance_known,store_other,sp,cursor,len,key]
  have ex38 := execute_and (prepared c.base 38 m38) _ (.Regidx 16) (.Regidx 15) (.Regidx 13) _ _
    (reg15 _ _ ((prepare_read (by decide)).trans lhs38)) (reg16 _ _ ((prepare_read (by decide)).trans rhs38)) (put13 _ _)
  let m39 := advanceRegister c.base 38 m38 .x13 (decision x)
  obtain ⟨h38,l39⟩ := l38.writeReg (j:=39) e .x13 (decision x) rfl (by decide) rfl ex38
  have r38 : Recorded c (event c.base 38) m38 m39 := h38.recorded rfl
  have val : m39.regs.get? .x13 = some (decision x) := advance_known _ _ _ _ _ (by decide)
  let u := go c.base 39 43 m39 (decision x = 0)
  obtain ⟨edge,l⟩ := l39.choose (j:=43) (k:=40) e rfl (decision x = 0) (branch39 e l39 val)
  have r39 : Recorded c (event c.base 39) m39 u := edge.recorded rfl
  have eq39 : m39.mem = (checked c p a x xs m).mem := eq37
  refine ⟨u,r18 (r19 (r20 (r21 (r22 (r23 (r24 (r25 (r26 (r27 (r28 (r29 (r30 (r31 (r32 (r33 (r34 (r35 (r36 (r37 (r38 (r39 (.done _)))))))))))))))))))))),l,?_,(go_mem _ _ _ _ _).trans eq39⟩
  simp (disch := decide) only [u,go_other,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,advance_other,advance_known,store_other,sp,cursor,len,key]

end Libp2p.GossipOutReady.RISCV64
