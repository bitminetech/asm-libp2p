import Proofs.SeenExpireRISCV64Start
import Proofs.SeenExpireRISCV64Read
import Proofs.SeenExpireRISCV64Transfer
import Proofs.SeenTailRISCV64Steps
import Proofs.ShellRoomRISCV64Steps
noncomputable section
namespace Libp2p.SeenExpire.RISCV64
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


theorem timed (e : Boundary c p s) {m : Machine} {x : Row} {xs : List Row}
    (h : Ready c p s t 12 m) (args : Params c t)
    (v : SeenDropTail.Valid (dropRequest c.q.cfg x xs))
    (used : t.regs.get? .x14 = some (word (xs.length+1)))
    (fields : Fields (loadWord p m) c.input c.q.cfg)
    (stamp : loadWord p m (timestamp c.table x) = x.stamp) :
    ∃ u, Segment c.base c.caller t (inspectTime c x) u ∧
      Ready c p s u (if c.q.cfg.now < x.stamp + c.q.cfg.ttl then 29 else 26) m ∧
      Params c u ∧ u.regs.get? .x15 = some (word x.del.target.index) := by
  obtain ⟨l12,sp,mem⟩ := h
  obtain ⟨idx,key,tab,cnt⟩ := args
  obtain ⟨_,_,head,cap,now,ttl⟩ := fields
  let m12 := t
  let delta := word c.q.cfg.head - word (xs.length+1)
  let mask := SeenTail.signMask delta
  let adj := mask &&& word c.q.cfg.capacity
  let row := delta + adj
  let pos := row * 96
  let addr := pos + c.table
  have slotOk : row = word x.del.target.index := slot_eq v
  have eff : addr + 40#64 = timestamp c.table x := by
    unfold timestamp addr pos
    rw [slotOk,BitVec.add_comm (word _ * _),word,BitVec.ofNat_mul]
    rfl
  have ptr12 : m12.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m12,go_other,advance_other,advance_known,sp,idx,key,tab,cnt,used]
  have ok12 : c.readable (c.input+24) 8 := ⟨rfl,.inr (.inr (.inl rfl))⟩
  have read12 : loadWord p m12 (c.input+24) = word c.q.cfg.head := by
    have same : m12.mem = m.mem := mem
    rw [sameRead p same]
    exact head
  let m13 := advanceRegister c.base 12 m12 .x15 (word c.q.cfg.head)
  obtain ⟨h12,l13⟩ := l12.load (j:=13) (ptr:=c.input) (a:=c.input+24) (word:=word c.q.cfg.head) e
    (.Regidx 11) (.Regidx 15) 24 .x15 id rfl ok12 (alignRead e ok12) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr12)) read12 put15 rfl (by decide) rfl
  have r12 : Recorded c (event c.base 12 (some (c.input+24,8))) m12 m13 := by
    apply h12.recorded
    change event c.base 12 ((m12.regs.get? .x11).map (fun y => (y + (24#64),8))) = _
    rw [ptr12]; rfl
  have ptr13 : m13.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m13,m12,go_other,advance_other,advance_known,sp,idx,key,tab,cnt,used]
  have ok13 : c.readable (c.input+32) 8 := ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩
  have read13 : loadWord p m13 (c.input+32) = word c.q.cfg.capacity := by
    have same : m13.mem = m.mem := mem
    rw [sameRead p same]
    exact cap
  let m14 := advanceRegister c.base 13 m13 .x16 (word c.q.cfg.capacity)
  obtain ⟨h13,l14⟩ := l13.load (j:=14) (ptr:=c.input) (a:=c.input+32) (word:=word c.q.cfg.capacity) e
    (.Regidx 11) (.Regidx 16) 32 .x16 id rfl ok13 (alignRead e ok13) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr13)) read13 put16 rfl (by decide) rfl
  have r13 : Recorded c (event c.base 13 (some (c.input+32,8))) m13 m14 := by
    apply h13.recorded
    change event c.base 13 ((m13.regs.get? .x11).map (fun y => (y + (32#64),8))) = _
    rw [ptr13]; rfl
  have src14_1 : m14.regs.get? .x15 = some (word c.q.cfg.head) := by
    simp (disch := decide) only [m14,m13,m12,go_other,advance_other,advance_known,sp,idx,key,tab,cnt,used]
  have read14_1 := reg15 (prepared c.base 14 m14) _ ((prepare_read (by decide)).trans src14_1)
  have src14_2 : m14.regs.get? .x14 = some (word (xs.length+1)) := by
    simp (disch := decide) only [m14,m13,m12,go_other,advance_other,advance_known,sp,idx,key,tab,cnt,used]
  have read14_2 := reg14 (prepared c.base 14 m14) _ ((prepare_read (by decide)).trans src14_2)
  have ex14 := ShellRoom.RISCV64.execute_sub (prepared c.base 14 m14) (put (prepared c.base 14 m14) .x15 (delta))
    (.Regidx 15) (.Regidx 14) (.Regidx 15) (word c.q.cfg.head) (word (xs.length+1)) read14_1 read14_2 rfl
  let m15 := advanceRegister c.base 14 m14 .x15 (delta)
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x15 (delta) rfl (by decide) rfl ex14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  have src15_1 : m15.regs.get? .x15 = some (delta) := by
    simp (disch := decide) only [m15,m14,m13,m12,go_other,advance_other,advance_known,sp,idx,key,tab,cnt,used]
  have read15_1 := reg15 (prepared c.base 15 m15) _ ((prepare_read (by decide)).trans src15_1)
  have ex15 := SeenTail.RISCV64.execute_srai63 (prepared c.base 15 m15) (put (prepared c.base 15 m15) .x17 (mask)) (.Regidx 15) (.Regidx 17) delta read15_1 rfl
  let m16 := advanceRegister c.base 15 m15 .x17 (mask)
  obtain ⟨h15,l16⟩ := l15.writeReg (j:=16) e .x17 (mask) rfl (by decide) rfl ex15
  have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
  have src16_1 : m16.regs.get? .x17 = some (mask) := by
    simp (disch := decide) only [m16,m15,m14,m13,m12,go_other,advance_other,advance_known,sp,idx,key,tab,cnt,used]
  have read16_1 := reg17 (prepared c.base 16 m16) _ ((prepare_read (by decide)).trans src16_1)
  have src16_2 : m16.regs.get? .x16 = some (word c.q.cfg.capacity) := by
    simp (disch := decide) only [m16,m15,m14,m13,m12,go_other,advance_other,advance_known,sp,idx,key,tab,cnt,used]
  have read16_2 := reg16 (prepared c.base 16 m16) _ ((prepare_read (by decide)).trans src16_2)
  have ex16 := ShellRoom.RISCV64.execute_and (prepared c.base 16 m16) (put (prepared c.base 16 m16) .x17 (adj))
    (.Regidx 17) (.Regidx 16) (.Regidx 17) (mask) (word c.q.cfg.capacity) read16_1 read16_2 rfl
  let m17 := advanceRegister c.base 16 m16 .x17 (adj)
  obtain ⟨h16,l17⟩ := l16.writeReg (j:=17) e .x17 (adj) rfl (by decide) rfl ex16
  have r16 : Recorded c (event c.base 16) m16 m17 := h16.recorded rfl
  have src17_1 : m17.regs.get? .x15 = some (delta) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,go_other,advance_other,advance_known,sp,idx,key,tab,cnt,used]
  have read17_1 := reg15 (prepared c.base 17 m17) _ ((prepare_read (by decide)).trans src17_1)
  have src17_2 : m17.regs.get? .x17 = some (adj) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,go_other,advance_other,advance_known,sp,idx,key,tab,cnt,used]
  have read17_2 := reg17 (prepared c.base 17 m17) _ ((prepare_read (by decide)).trans src17_2)
  have ex17 := ShellSize.RISCV64.execute_add (prepared c.base 17 m17)
    (.Regidx 15) (.Regidx 17) (.Regidx 15) (delta) (adj) (put (prepared c.base 17 m17) .x15 (row)) read17_1 read17_2 rfl
  let m18 := advanceRegister c.base 17 m17 .x15 (row)
  obtain ⟨h17,l18⟩ := l17.writeReg (j:=18) e .x15 (row) rfl (by decide) rfl ex17
  have r17 : Recorded c (event c.base 17) m17 m18 := h17.recorded rfl
  have ex18 := Observed.RISCV64.execute_addi (prepared c.base 18 m18) (put (prepared c.base 18 m18) .x16 (96)) (.Regidx 0) (.Regidx 16) 96 0 rfl rfl
  let m19 := advanceRegister c.base 18 m18 .x16 (96)
  obtain ⟨h18,l19⟩ := l18.writeReg (j:=19) e .x16 (96) rfl (by decide) rfl ex18
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  have src19_1 : m19.regs.get? .x15 = some (row) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,m14,m13,m12,go_other,advance_other,advance_known,sp,idx,key,tab,cnt,used]
  have read19_1 := reg15 (prepared c.base 19 m19) _ ((prepare_read (by decide)).trans src19_1)
  have src19_2 : m19.regs.get? .x16 = some (96) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,m14,m13,m12,go_other,advance_other,advance_known,sp,idx,key,tab,cnt,used]
  have read19_2 := reg16 (prepared c.base 19 m19) _ ((prepare_read (by decide)).trans src19_2)
  have ex19 := ShellSize.RISCV64.execute_multiply (prepared c.base 19 m19)
    (.Regidx 15) (.Regidx 16) (.Regidx 16) (row) (96) (put (prepared c.base 19 m19) .x16 (pos)) read19_1 read19_2 rfl
  let m20 := advanceRegister c.base 19 m19 .x16 (pos)
  obtain ⟨h19,l20⟩ := l19.writeReg (j:=20) e .x16 (pos) rfl (by decide) rfl ex19
  have r19 : Recorded c (event c.base 19) m19 m20 := h19.recorded rfl
  have src20_1 : m20.regs.get? .x16 = some (pos) := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,m15,m14,m13,m12,go_other,advance_other,advance_known,sp,idx,key,tab,cnt,used]
  have read20_1 := reg16 (prepared c.base 20 m20) _ ((prepare_read (by decide)).trans src20_1)
  have src20_2 : m20.regs.get? .x12 = some (c.table) := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,m15,m14,m13,m12,go_other,advance_other,advance_known,sp,idx,key,tab,cnt,used]
  have read20_2 := reg12 (prepared c.base 20 m20) _ ((prepare_read (by decide)).trans src20_2)
  have ex20 := ShellSize.RISCV64.execute_add (prepared c.base 20 m20)
    (.Regidx 16) (.Regidx 12) (.Regidx 16) (pos) (c.table) (put (prepared c.base 20 m20) .x16 (addr)) read20_1 read20_2 rfl
  let m21 := advanceRegister c.base 20 m20 .x16 (addr)
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x16 (addr) rfl (by decide) rfl ex20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl

  have okStamp : c.readable (timestamp c.table x) 8 := by
    refine ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr ⟨x.del.target.index*96+40, timestamp_fits v, ?_, ?_⟩)))))⟩
    · omega
    · unfold timestamp word
      rw [BitVec.ofNat_add,BitVec.add_assoc]
      rfl
  have ptr21 : m21.regs.get? .x16 = some (addr) := by
    simp (disch := decide) only [m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,go_other,advance_other,advance_known,sp,idx,key,tab,cnt,used]
  have ok21 : c.readable (timestamp c.table x) 8 := ⟨rfl,okStamp.2⟩
  have read21 : loadWord p m21 (timestamp c.table x) = x.stamp := by
    have same : m21.mem = m.mem := mem
    rw [sameRead p same]
    exact stamp
  let m22 := advanceRegister c.base 21 m21 .x16 (x.stamp)
  obtain ⟨h21,l22⟩ := l21.load (j:=22) (ptr:=addr) (a:=timestamp c.table x) (word:=x.stamp) e
    (.Regidx 16) (.Regidx 16) 40 .x16 id rfl ok21 (alignRead e ok21) eff
    (reg16 _ _ ((prepare_read (by decide)).trans ptr21)) read21 put16 rfl (by decide) rfl
  have r21 : Recorded c (event c.base 21 (some (timestamp c.table x,8))) m21 m22 := by
    apply h21.recorded
    change event c.base 21 ((m21.regs.get? .x16).map (fun y => (y + (40#64),8))) = _
    rw [ptr21]; simp only [Option.map_some,eff]
  have ptr22 : m22.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,go_other,advance_other,advance_known,sp,idx,key,tab,cnt,used]
  have ok22 : c.readable (c.input+48) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inl rfl)))))⟩
  have read22 : loadWord p m22 (c.input+48) = c.q.cfg.ttl := by
    have same : m22.mem = m.mem := mem
    rw [sameRead p same]
    exact ttl
  let m23 := advanceRegister c.base 22 m22 .x17 (c.q.cfg.ttl)
  obtain ⟨h22,l23⟩ := l22.load (j:=23) (ptr:=c.input) (a:=c.input+48) (word:=c.q.cfg.ttl) e
    (.Regidx 11) (.Regidx 17) 48 .x17 id rfl ok22 (alignRead e ok22) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr22)) read22 put17 rfl (by decide) rfl
  have r22 : Recorded c (event c.base 22 (some (c.input+48,8))) m22 m23 := by
    apply h22.recorded
    change event c.base 22 ((m22.regs.get? .x11).map (fun y => (y + (48#64),8))) = _
    rw [ptr22]; rfl
  have src23_1 : m23.regs.get? .x16 = some (x.stamp) := by
    simp (disch := decide) only [m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,go_other,advance_other,advance_known,sp,idx,key,tab,cnt,used]
  have read23_1 := reg16 (prepared c.base 23 m23) _ ((prepare_read (by decide)).trans src23_1)
  have src23_2 : m23.regs.get? .x17 = some (c.q.cfg.ttl) := by
    simp (disch := decide) only [m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,go_other,advance_other,advance_known,sp,idx,key,tab,cnt,used]
  have read23_2 := reg17 (prepared c.base 23 m23) _ ((prepare_read (by decide)).trans src23_2)
  have ex23 := ShellSize.RISCV64.execute_add (prepared c.base 23 m23)
    (.Regidx 16) (.Regidx 17) (.Regidx 16) (x.stamp) (c.q.cfg.ttl) (put (prepared c.base 23 m23) .x16 (x.stamp + c.q.cfg.ttl)) read23_1 read23_2 rfl
  let m24 := advanceRegister c.base 23 m23 .x16 (x.stamp + c.q.cfg.ttl)
  obtain ⟨h23,l24⟩ := l23.writeReg (j:=24) e .x16 (x.stamp + c.q.cfg.ttl) rfl (by decide) rfl ex23
  have r23 : Recorded c (event c.base 23) m23 m24 := h23.recorded rfl
  have ptr24 : m24.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,go_other,advance_other,advance_known,sp,idx,key,tab,cnt,used]
  have ok24 : c.readable (c.input+40) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inl rfl))))⟩
  have read24 : loadWord p m24 (c.input+40) = c.q.cfg.now := by
    have same : m24.mem = m.mem := mem
    rw [sameRead p same]
    exact now
  let m25 := advanceRegister c.base 24 m24 .x17 (c.q.cfg.now)
  obtain ⟨h24,l25⟩ := l24.load (j:=25) (ptr:=c.input) (a:=c.input+40) (word:=c.q.cfg.now) e
    (.Regidx 11) (.Regidx 17) 40 .x17 id rfl ok24 (alignRead e ok24) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr24)) read24 put17 rfl (by decide) rfl
  have r24 : Recorded c (event c.base 24 (some (c.input+40,8))) m24 m25 := by
    apply h24.recorded
    change event c.base 24 ((m24.regs.get? .x11).map (fun y => (y + (40#64),8))) = _
    rw [ptr24]; rfl

  have v25 : m25.regs.get? .x17 = some c.q.cfg.now := advance_known _ _ _ _ _ (by decide)
  have w25 : m25.regs.get? .x16 = some (x.stamp+c.q.cfg.ttl) := by
    simp (disch := decide) only [m25,m24,advance_other,advance_known]
  let m26 := go c.base 25 29 m25 (c.q.cfg.now < x.stamp + c.q.cfg.ttl)
  obtain ⟨h25,l26⟩ := l25.choose (j:=29) (k:=26) e rfl (c.q.cfg.now < x.stamp + c.q.cfg.ttl)
    (branch25 e l25 v25 w25)
  have r25 : Recorded c (event c.base 25) m25 m26 := h25.recorded rfl
  refine ⟨m26,r12 (r13 (r14 (r15 (r16 (r17 (r18 (r19 (r20 (r21 (r22 (r23 (r24 (r25 (.done _)))))))))))))),⟨l26,?_,(go_mem _ _ _ _ _).trans mem⟩,⟨?_,?_,?_,?_⟩,?_⟩
  all_goals simp (disch := decide) only [m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,go_other,advance_other,advance_known,sp,idx,key,tab,cnt,used,slotOk]

end Libp2p.SeenExpire.RISCV64
