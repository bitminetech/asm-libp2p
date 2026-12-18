import Proofs.GSIDontWantRISCV64Ready
noncomputable section
namespace Libp2p.GSIDontWant.RISCV64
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


variable {cur cell count : Word} {x : Entry} {m : Machine} {n : Nat}
theorem readPartial (e : Boundary c p s) (l31 : Live c p s t 31) (mem : t.mem = m.mem) (sp : t.regs.get? .x2 = some c.frame) (state : t.regs.get? .x10 = some c.state) (input : t.regs.get? .x11 = some c.request) (num : t.regs.get? .x12 = some count) (ix : t.regs.get? .x13 = some cur) (loc : t.regs.get? .x14 = some cell) (st : Delta p c.rest (spills c p s) t) (fl : t.regs.get? .x17 = some x.packet.push.flags) (mb : t.regs.get? .x16 = some x.membership) :
    ∃ u, Segment c.base c.caller t (partialPath c) u ∧ Live c p s u (if partialMask c.q x ≠ 0 then 47 else 36) ∧
      u.mem = m.mem ∧ u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some c.request ∧ u.regs.get? .x12 = some count ∧ u.regs.get? .x13 = some cur ∧ u.regs.get? .x14 = some cell := by
  let m31 := t
  have src31 : m31.regs.get? .x17 = some (x.packet.push.flags) := by
    simp (disch := decide) only [m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,fl,mb,partialMask,BitVec.add_zero] <;> rfl
  have ex31 := GossipOutReady.RISCV64.execute_srli2 (prepared c.base 31 m31) _ (.Regidx 17) (.Regidx 17) (x.packet.push.flags)
    (reg17 _ _ ((prepare_read (by decide)).trans src31)) (put17 _ _)
  let m32 := advanceRegister c.base 31 m31 .x17 ((x.packet.push.flags) >>> 2)
  obtain ⟨h31,l32⟩ := l31.writeReg (j:=32) e .x17 ((x.packet.push.flags) >>> 2) rfl (by decide) rfl ex31
  have r31 : Recorded c (event c.base 31) m31 m32 := h31.recorded rfl
  have lhs32 : m32.regs.get? .x16 = some (x.membership) := by
    simp (disch := decide) only [m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,fl,mb,partialMask,BitVec.add_zero] <;> rfl
  have rhs32 : m32.regs.get? .x17 = some ((x.packet.push.flags >>> 2)) := by
    simp (disch := decide) only [m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,fl,mb,partialMask,BitVec.add_zero] <;> rfl
  have ex32 := GossipOutReady.RISCV64.execute_and (prepared c.base 32 m32) _ (.Regidx 17) (.Regidx 16) (.Regidx 15) _ _
    (reg16 _ _ ((prepare_read (by decide)).trans lhs32)) (reg17 _ _ ((prepare_read (by decide)).trans rhs32)) (put15 _ _)
  let m33 := advanceRegister c.base 32 m32 .x15 (x.membership &&& (x.packet.push.flags >>> 2))
  obtain ⟨h32,l33⟩ := l32.writeReg (j:=33) e .x15 (x.membership &&& (x.packet.push.flags >>> 2)) rfl (by decide) rfl ex32
  have r32 : Recorded c (event c.base 32) m32 m33 := h32.recorded rfl
  have ptr33 : m33.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,fl,mb,partialMask,BitVec.add_zero] <;> rfl
  have ok33 : c.readable (c.request+32) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))⟩
  have read33 : loadWord p m33 (c.request+32) = mask c.q := by
    exact (requestAt e ((ownedChange e st).same rfl) 32 (by decide)).trans e.fields.2.2.2.2.2.2.2.1
  let m34 := advanceRegister c.base 33 m33 .x16 (mask c.q)
  obtain ⟨h33,l34⟩ := l33.load (j:=34) (ptr:=c.request) (a:=c.request+32) (word:=mask c.q) e
    (.Regidx 11) (.Regidx 16) 32 .x16 id rfl ok33 (alignRead e ok33) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr33))
    read33 put16 rfl (by decide) rfl
  have r33 : Recorded c (event c.base 33 (some (c.request+32,8))) m33 m34 := by
    apply h33.recorded
    change event c.base 33 ((m33.regs.get? .x11).map (fun y => (y + (32#64),8))) = _
    rw [ptr33]; rfl
  have lhs34 : m34.regs.get? .x15 = some ((x.membership &&& (x.packet.push.flags >>> 2))) := by
    simp (disch := decide) only [m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,fl,mb,partialMask,BitVec.add_zero] <;> rfl
  have rhs34 : m34.regs.get? .x16 = some (mask c.q) := by
    simp (disch := decide) only [m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,fl,mb,partialMask,BitVec.add_zero] <;> rfl
  have ex34 := GossipOutReady.RISCV64.execute_and (prepared c.base 34 m34) _ (.Regidx 16) (.Regidx 15) (.Regidx 15) _ _
    (reg15 _ _ ((prepare_read (by decide)).trans lhs34)) (reg16 _ _ ((prepare_read (by decide)).trans rhs34)) (put15 _ _)
  let m35 := advanceRegister c.base 34 m34 .x15 (partialMask c.q x)
  obtain ⟨h34,l35⟩ := l34.writeReg (j:=35) e .x15 (partialMask c.q x) rfl (by decide) rfl ex34
  have r34 : Recorded c (event c.base 34) m34 m35 := h34.recorded rfl
  have bl : m35.regs.get? .x15 = some (partialMask c.q x) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,fl,mb,partialMask,BitVec.add_zero] <;> rfl
  let m36 := go c.base 35 47 m35 (partialMask c.q x ≠ 0#64)
  obtain ⟨h35,l36⟩ := l35.choose (j:=47) (k:=36) e rfl (partialMask c.q x ≠ 0#64) (branch35 e l35 bl)
  have r35 : Recorded c (event c.base 35) m35 m36 := h35.recorded rfl
  refine ⟨m36,r31 (r32 (r33 (r34 (r35 (.done _))))),l36,(go_mem _ _ _ _ _).trans mem,?_,?_,?_,?_,?_,?_⟩
  · simp (disch := decide) only [m36,m35,m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,fl,mb,partialMask,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m36,m35,m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,fl,mb,partialMask,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m36,m35,m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,fl,mb,partialMask,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m36,m35,m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,fl,mb,partialMask,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m36,m35,m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,fl,mb,partialMask,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m36,m35,m34,m33,m32,m31,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,fl,mb,partialMask,BitVec.add_zero] <;> rfl

end Libp2p.GSIDontWant.RISCV64
