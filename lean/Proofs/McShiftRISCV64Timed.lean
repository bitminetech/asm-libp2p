import Proofs.McShiftRISCV64Start
import Proofs.McShiftRISCV64Read
import Proofs.McShiftRISCV64Transfer
import Proofs.SeenTailRISCV64Steps
import Proofs.ShellRoomRISCV64Steps
noncomputable section
namespace Libp2p.McShift.RISCV64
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


structure Params (c : Call) (x : Row) (u : Machine) : Prop where
  state : u.regs.get? .x10 = some c.state
  addr : u.regs.get? .x14 = some (c.state+offset c.q.cfg x)
  cap : u.regs.get? .x16 = some (word c.q.cfg.capacity)
  idx : u.regs.get? .x15 = some (word x.del.target.index)
  stride : u.regs.get? .x13 = some (word c.q.cfg.stride)
  pos : u.regs.get? .x12 = some (offset c.q.cfg x)

theorem timed (e : Boundary c p s) {m : Machine} {x : Row} {xs : List Row}
    (h : Ready c p s t 6 m) (args : t.regs.get? .x10 = some c.state)
    (v : RowValid c.q.cfg x xs)
    (used : t.regs.get? .x14 = some (word (xs.length+1)))
    (fields : Fields (loadWord p m) c.state c.q.cfg)
    (stamp : loadWord p m (c.state+offset c.q.cfg x+64) = x.stamp)
    (member : x ∈ c.q.rows) :
    ∃ u, Segment c.base c.caller t (inspectTime c x) u ∧
      Ready c p s u (if c.q.cfg.now < x.stamp + c.q.cfg.ttl then 32 else 22) m ∧
      Params c x u := by
  obtain ⟨l6,sp,mem⟩ := h
  obtain ⟨head,cap,stride,entries,now,ttl⟩ := fields
  let m6 := t
  let delta := word c.q.cfg.head - word (xs.length+1)
  let mask := SeenTail.signMask delta
  let adj := mask &&& word c.q.cfg.capacity
  let row := delta + adj
  let pos := row * word c.q.cfg.stride
  let off := word c.q.cfg.entries + pos
  let addr := c.state + off
  have slotOk : row = word x.del.target.index := slot_eq v
  have offOk : off = offset c.q.cfg x := by unfold off pos; rw [slotOk, offset_eq]
  have addrOk : addr = c.state + offset c.q.cfg x := congrArg (c.state+·) offOk
  have ptr6 : m6.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m6,go_other,advance_other,advance_known,sp,args,used]
  have ok6 : c.readable (c.state+1544) 8 := ⟨rfl,.inr (.inr (.inl rfl))⟩
  have read6 : loadWord p m6 (c.state+1544) = word c.q.cfg.head := by
    have same : m6.mem = m.mem := mem
    rw [sameRead p same]
    exact head
  let m7 := advanceRegister c.base 6 m6 .x15 (word c.q.cfg.head)
  obtain ⟨h6,l7⟩ := l6.load (j:=7) (ptr:=c.state) (a:=c.state+1544) (word:=word c.q.cfg.head) e
    (.Regidx 10) (.Regidx 15) 1544 .x15 id rfl ok6 (alignRead e ok6) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr6)) read6 put15 rfl (by decide) rfl
  have r6 : Recorded c (event c.base 6 (some (c.state+1544,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x10).map (fun y => (y + (1544#64),8))) = _
    rw [ptr6]; rfl
  have ptr7 : m7.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m7,m6,go_other,advance_other,advance_known,sp,args,used]
  have ok7 : c.readable (c.state+1400) 8 := ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩
  have read7 : loadWord p m7 (c.state+1400) = word c.q.cfg.capacity := by
    have same : m7.mem = m.mem := mem
    rw [sameRead p same]
    exact cap
  let m8 := advanceRegister c.base 7 m7 .x16 (word c.q.cfg.capacity)
  obtain ⟨h7,l8⟩ := l7.load (j:=8) (ptr:=c.state) (a:=c.state+1400) (word:=word c.q.cfg.capacity) e
    (.Regidx 10) (.Regidx 16) 1400 .x16 id rfl ok7 (alignRead e ok7) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr7)) read7 put16 rfl (by decide) rfl
  have r7 : Recorded c (event c.base 7 (some (c.state+1400,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x10).map (fun y => (y + (1400#64),8))) = _
    rw [ptr7]; rfl
  have src8_1 : m8.regs.get? .x15 = some (word c.q.cfg.head) := by
    simp (disch := decide) only [m8,m7,m6,go_other,advance_other,advance_known,sp,args,used]
  have read8_1 := reg15 (prepared c.base 8 m8) _ ((prepare_read (by decide)).trans src8_1)
  have src8_2 : m8.regs.get? .x14 = some (word (xs.length+1)) := by
    simp (disch := decide) only [m8,m7,m6,go_other,advance_other,advance_known,sp,args,used]
  have read8_2 := reg14 (prepared c.base 8 m8) _ ((prepare_read (by decide)).trans src8_2)
  have ex8 := ShellRoom.RISCV64.execute_sub (prepared c.base 8 m8) (put (prepared c.base 8 m8) .x15 (delta))
    (.Regidx 15) (.Regidx 14) (.Regidx 15) (word c.q.cfg.head) (word (xs.length+1)) read8_1 read8_2 rfl
  let m9 := advanceRegister c.base 8 m8 .x15 (delta)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x15 (delta) rfl (by decide) rfl ex8
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  have src9_1 : m9.regs.get? .x15 = some (delta) := by
    simp (disch := decide) only [m9,m8,m7,m6,go_other,advance_other,advance_known,sp,args,used]
  have read9_1 := reg15 (prepared c.base 9 m9) _ ((prepare_read (by decide)).trans src9_1)
  have ex9 := SeenTail.RISCV64.execute_srai63 (prepared c.base 9 m9) (put (prepared c.base 9 m9) .x17 (mask)) (.Regidx 15) (.Regidx 17) delta read9_1 rfl
  let m10 := advanceRegister c.base 9 m9 .x17 (mask)
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x17 (mask) rfl (by decide) rfl ex9
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
  have src10_1 : m10.regs.get? .x17 = some (mask) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,go_other,advance_other,advance_known,sp,args,used]
  have read10_1 := reg17 (prepared c.base 10 m10) _ ((prepare_read (by decide)).trans src10_1)
  have src10_2 : m10.regs.get? .x16 = some (word c.q.cfg.capacity) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,go_other,advance_other,advance_known,sp,args,used]
  have read10_2 := reg16 (prepared c.base 10 m10) _ ((prepare_read (by decide)).trans src10_2)
  have ex10 := ShellRoom.RISCV64.execute_and (prepared c.base 10 m10) (put (prepared c.base 10 m10) .x17 (adj))
    (.Regidx 17) (.Regidx 16) (.Regidx 17) (mask) (word c.q.cfg.capacity) read10_1 read10_2 rfl
  let m11 := advanceRegister c.base 10 m10 .x17 (adj)
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=11) e .x17 (adj) rfl (by decide) rfl ex10
  have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl
  have src11_1 : m11.regs.get? .x15 = some (delta) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,go_other,advance_other,advance_known,sp,args,used]
  have read11_1 := reg15 (prepared c.base 11 m11) _ ((prepare_read (by decide)).trans src11_1)
  have src11_2 : m11.regs.get? .x17 = some (adj) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,go_other,advance_other,advance_known,sp,args,used]
  have read11_2 := reg17 (prepared c.base 11 m11) _ ((prepare_read (by decide)).trans src11_2)
  have ex11 := ShellSize.RISCV64.execute_add (prepared c.base 11 m11)
    (.Regidx 15) (.Regidx 17) (.Regidx 15) (delta) (adj) (put (prepared c.base 11 m11) .x15 (row)) read11_1 read11_2 rfl
  let m12 := advanceRegister c.base 11 m11 .x15 (row)
  obtain ⟨h11,l12⟩ := l11.writeReg (j:=12) e .x15 (row) rfl (by decide) rfl ex11
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  have ptr12 : m12.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,go_other,advance_other,advance_known,sp,args,used]
  have ok12 : c.readable (c.state+1416) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inl rfl))))⟩
  have read12 : loadWord p m12 (c.state+1416) = word c.q.cfg.stride := by
    have same : m12.mem = m.mem := mem
    rw [sameRead p same]
    exact stride
  let m13 := advanceRegister c.base 12 m12 .x13 (word c.q.cfg.stride)
  obtain ⟨h12,l13⟩ := l12.load (j:=13) (ptr:=c.state) (a:=c.state+1416) (word:=word c.q.cfg.stride) e
    (.Regidx 10) (.Regidx 13) 1416 .x13 id rfl ok12 (alignRead e ok12) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr12)) read12 put13 rfl (by decide) rfl
  have r12 : Recorded c (event c.base 12 (some (c.state+1416,8))) m12 m13 := by
    apply h12.recorded
    change event c.base 12 ((m12.regs.get? .x10).map (fun y => (y + (1416#64),8))) = _
    rw [ptr12]; rfl
  have ptr13 : m13.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,m6,go_other,advance_other,advance_known,sp,args,used]
  have ok13 : c.readable (c.state+1392) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inl rfl)))))⟩
  have read13 : loadWord p m13 (c.state+1392) = word c.q.cfg.entries := by
    have same : m13.mem = m.mem := mem
    rw [sameRead p same]
    exact entries
  let m14 := advanceRegister c.base 13 m13 .x12 (word c.q.cfg.entries)
  obtain ⟨h13,l14⟩ := l13.load (j:=14) (ptr:=c.state) (a:=c.state+1392) (word:=word c.q.cfg.entries) e
    (.Regidx 10) (.Regidx 12) 1392 .x12 id rfl ok13 (alignRead e ok13) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr13)) read13 put12 rfl (by decide) rfl
  have r13 : Recorded c (event c.base 13 (some (c.state+1392,8))) m13 m14 := by
    apply h13.recorded
    change event c.base 13 ((m13.regs.get? .x10).map (fun y => (y + (1392#64),8))) = _
    rw [ptr13]; rfl
  have src14_1 : m14.regs.get? .x15 = some (row) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,go_other,advance_other,advance_known,sp,args,used]
  have read14_1 := reg15 (prepared c.base 14 m14) _ ((prepare_read (by decide)).trans src14_1)
  have src14_2 : m14.regs.get? .x13 = some (word c.q.cfg.stride) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,go_other,advance_other,advance_known,sp,args,used]
  have read14_2 := reg13 (prepared c.base 14 m14) _ ((prepare_read (by decide)).trans src14_2)
  have ex14 := ShellSize.RISCV64.execute_multiply (prepared c.base 14 m14)
    (.Regidx 15) (.Regidx 13) (.Regidx 14) (row) (word c.q.cfg.stride) (put (prepared c.base 14 m14) .x14 (pos)) read14_1 read14_2 rfl
  let m15 := advanceRegister c.base 14 m14 .x14 (pos)
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x14 (pos) rfl (by decide) rfl ex14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  have src15_1 : m15.regs.get? .x12 = some (word c.q.cfg.entries) := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,go_other,advance_other,advance_known,sp,args,used]
  have read15_1 := reg12 (prepared c.base 15 m15) _ ((prepare_read (by decide)).trans src15_1)
  have src15_2 : m15.regs.get? .x14 = some (pos) := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,go_other,advance_other,advance_known,sp,args,used]
  have read15_2 := reg14 (prepared c.base 15 m15) _ ((prepare_read (by decide)).trans src15_2)
  have ex15 := ShellSize.RISCV64.execute_add (prepared c.base 15 m15)
    (.Regidx 12) (.Regidx 14) (.Regidx 12) (word c.q.cfg.entries) (pos) (put (prepared c.base 15 m15) .x12 (off)) read15_1 read15_2 rfl
  let m16 := advanceRegister c.base 15 m15 .x12 (off)
  obtain ⟨h15,l16⟩ := l15.writeReg (j:=16) e .x12 (off) rfl (by decide) rfl ex15
  have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
  have src16_1 : m16.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,go_other,advance_other,advance_known,sp,args,used]
  have read16_1 := reg10 (prepared c.base 16 m16) _ ((prepare_read (by decide)).trans src16_1)
  have src16_2 : m16.regs.get? .x12 = some (off) := by
    simp (disch := decide) only [m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,go_other,advance_other,advance_known,sp,args,used]
  have read16_2 := reg12 (prepared c.base 16 m16) _ ((prepare_read (by decide)).trans src16_2)
  have ex16 := ShellSize.RISCV64.execute_add (prepared c.base 16 m16)
    (.Regidx 10) (.Regidx 12) (.Regidx 14) (c.state) (off) (put (prepared c.base 16 m16) .x14 (addr)) read16_1 read16_2 rfl
  let m17 := advanceRegister c.base 16 m16 .x14 (addr)
  obtain ⟨h16,l17⟩ := l16.writeReg (j:=17) e .x14 (addr) rfl (by decide) rfl ex16
  have r16 : Recorded c (event c.base 16) m16 m17 := h16.recorded rfl
  have ptr17 : m17.regs.get? .x14 = some (c.state+offset c.q.cfg x) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,go_other,advance_other,advance_known,sp,args,used,addrOk]
  have ok17 : c.readable (c.state+offset c.q.cfg x+64) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨x,member,.inl rfl⟩))))))))⟩
  have read17 : loadWord p m17 (c.state+offset c.q.cfg x+64) = x.stamp := by
    have same : m17.mem = m.mem := mem
    rw [sameRead p same]
    exact stamp
  let m18 := advanceRegister c.base 17 m17 .x17 (x.stamp)
  obtain ⟨h17,l18⟩ := l17.load (j:=18) (ptr:=c.state+offset c.q.cfg x) (a:=c.state+offset c.q.cfg x+64) (word:=x.stamp) e
    (.Regidx 14) (.Regidx 17) 64 .x17 id rfl ok17 (alignRead e ok17) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr17)) read17 put17 rfl (by decide) rfl
  have r17 : Recorded c (event c.base 17 (some (c.state+offset c.q.cfg x+64,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x14).map (fun y => (y + (64#64),8))) = _
    rw [ptr17]; rfl
  have ptr18 : m18.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,go_other,advance_other,advance_known,sp,args,used]
  have ok18 : c.readable (c.state+808) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))⟩
  have read18 : loadWord p m18 (c.state+808) = c.q.cfg.ttl := by
    have same : m18.mem = m.mem := mem
    rw [sameRead p same]
    exact ttl
  let m19 := advanceRegister c.base 18 m18 .x11 (c.q.cfg.ttl)
  obtain ⟨h18,l19⟩ := l18.load (j:=19) (ptr:=c.state) (a:=c.state+808) (word:=c.q.cfg.ttl) e
    (.Regidx 10) (.Regidx 11) 808 .x11 id rfl ok18 (alignRead e ok18) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr18)) read18 put11 rfl (by decide) rfl
  have r18 : Recorded c (event c.base 18 (some (c.state+808,8))) m18 m19 := by
    apply h18.recorded
    change event c.base 18 ((m18.regs.get? .x10).map (fun y => (y + (808#64),8))) = _
    rw [ptr18]; rfl
  have src19_1 : m19.regs.get? .x17 = some (x.stamp) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,go_other,advance_other,advance_known,sp,args,used]
  have read19_1 := reg17 (prepared c.base 19 m19) _ ((prepare_read (by decide)).trans src19_1)
  have src19_2 : m19.regs.get? .x11 = some (c.q.cfg.ttl) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,go_other,advance_other,advance_known,sp,args,used]
  have read19_2 := reg11 (prepared c.base 19 m19) _ ((prepare_read (by decide)).trans src19_2)
  have ex19 := ShellSize.RISCV64.execute_add (prepared c.base 19 m19)
    (.Regidx 17) (.Regidx 11) (.Regidx 17) (x.stamp) (c.q.cfg.ttl) (put (prepared c.base 19 m19) .x17 (x.stamp + c.q.cfg.ttl)) read19_1 read19_2 rfl
  let m20 := advanceRegister c.base 19 m19 .x17 (x.stamp + c.q.cfg.ttl)
  obtain ⟨h19,l20⟩ := l19.writeReg (j:=20) e .x17 (x.stamp + c.q.cfg.ttl) rfl (by decide) rfl ex19
  have r19 : Recorded c (event c.base 19) m19 m20 := h19.recorded rfl
  have ptr20 : m20.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,go_other,advance_other,advance_known,sp,args,used]
  have ok20 : c.readable (c.state+1568) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))⟩
  have read20 : loadWord p m20 (c.state+1568) = c.q.cfg.now := by
    have same : m20.mem = m.mem := mem
    rw [sameRead p same]
    exact now
  let m21 := advanceRegister c.base 20 m20 .x11 (c.q.cfg.now)
  obtain ⟨h20,l21⟩ := l20.load (j:=21) (ptr:=c.state) (a:=c.state+1568) (word:=c.q.cfg.now) e
    (.Regidx 10) (.Regidx 11) 1568 .x11 id rfl ok20 (alignRead e ok20) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr20)) read20 put11 rfl (by decide) rfl
  have r20 : Recorded c (event c.base 20 (some (c.state+1568,8))) m20 m21 := by
    apply h20.recorded
    change event c.base 20 ((m20.regs.get? .x10).map (fun y => (y + (1568#64),8))) = _
    rw [ptr20]; rfl

  have v21 : m21.regs.get? .x11 = some c.q.cfg.now := advance_known _ _ _ _ _ (by decide)
  have w21 : m21.regs.get? .x17 = some (x.stamp+c.q.cfg.ttl) := by
    simp (disch := decide) only [m21,m20,advance_other,advance_known]
  let m22 := go c.base 21 32 m21 (c.q.cfg.now < x.stamp + c.q.cfg.ttl)
  obtain ⟨h21,l22⟩ := l21.choose (j:=32) (k:=22) e rfl (c.q.cfg.now < x.stamp + c.q.cfg.ttl)
    (branch21 e l21 v21 w21)
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  refine ⟨m22,r6 (r7 (r8 (r9 (r10 (r11 (r12 (r13 (r14 (r15 (r16 (r17 (r18 (r19 (r20 (r21 (.done _)))))))))))))))),⟨l22,?_,(go_mem _ _ _ _ _).trans mem⟩,⟨?_,?_,?_,?_,?_,?_⟩⟩
  all_goals simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,go_other,advance_other,advance_known,sp,args,used,slotOk,offOk,addrOk]

end Libp2p.McShift.RISCV64
