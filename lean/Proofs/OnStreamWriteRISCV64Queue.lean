import Proofs.OnStreamWriteRISCV64Result
noncomputable section
namespace Libp2p.OnStreamWrite.RISCV64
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


attribute [local instance] AppStream.RISCV64.fixedPlacement AppStream.RISCV64.fixedStream

variable {z : Machine}

theorem testStatus (e : Boundary c p s) (l28 : Live c p s t 28)
    (sp : t.regs.get? .x2 = some c.frame) (status : t.regs.get? .x10 = some (StreamQueue.status c.q.queue)) :
    ∃ u, SegmentAt c t [event c.base 28] u ∧
      Live c p s u (if StreamQueue.status c.q.queue = 0 then 35 else 29) ∧
      u.mem = t.mem ∧ u.regs.get? .x2 = some c.frame := by
  let m28 := t
  have branchVal28 : m28.regs.get? .x10 = some (StreamQueue.status c.q.queue) := by
    exact status
  let m29 := go c.base 28 35 m28 (StreamQueue.status c.q.queue = 0)
  obtain ⟨h28,l29⟩ := l28.choose (j:=35) (k:=29) e rfl (StreamQueue.status c.q.queue = 0)
    (branch28 e l28 branchVal28)
  have r28 : Recorded c (event c.base 28) m28 m29 := h28.recorded rfl
  exact ⟨m29,r28 (.done _),l29,go_mem _ _ _ _ _,(go_other _ _ _ _ _ _ (by decide) (by decide)).trans sp⟩

theorem issueQueue (e : Boundary c p s) (check : CheckMem c p s z) (a : Active c.q) (f : Fits c.q)
    (l23 : Live c p s t 23) (sp : t.regs.get? .x2 = some c.frame)
    (state : t.regs.get? .x10 = some c.state) (req : t.regs.get? .x11 = some c.request)
    (bytes : t.regs.get? .x14 = some (count c.q)) (mem : t.mem = (marked c p z).mem)
    (d : Delta p c.rest (spills c p s) t) :
    ∃ u, QueueRun c p t u ∧ Live c p s u (if StreamQueue.status c.q.queue = 0 then 35 else 29) ∧
      u.mem = (enqueue c p (marked c p z)).mem ∧ u.regs.get? .x2 = some c.frame ∧
      Delta p c.rest (spills c p s) u := by
  let m23 := t
  have ptr23 : m23.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m23,sp,state,req,bytes]
  let m24 := storeAdvanced p c.base 23 m23 (c.frame+40) (0#64)
  obtain ⟨h23,l24⟩ := l23.store (j:=24) (word:=0#64) (ptr:=c.frame) (a:=c.frame+40) e
    (.Regidx 0) (.Regidx 2) 40 rfl (.inr (.inr (.inr (.inr (.inl rfl)))) : c.writable (c.frame+40)) (alignWrite e (.inr (.inr (.inr (.inr (.inl rfl)))) : c.writable (c.frame+40))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr23))
    (show (rX_bits (.Regidx 0)).run (prepared c.base 23 m23) = .ok 0#64 _ from rfl) rfl
  have r23 : Recorded c (event c.base 23 (some (c.frame+40,8))) m23 m24 := by
    apply h23.recorded
    change event c.base 23 ((m23.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [ptr23]; rfl
  have ptr24 : m24.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m24,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m23,sp,state,req,bytes]
  have val24 : m24.regs.get? .x14 = some (count c.q) := by
    simp (disch := decide) only [m24,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m23,sp,state,req,bytes]
  let m25 := storeAdvanced p c.base 24 m24 (c.frame+48) (count c.q)
  obtain ⟨h24,l25⟩ := l24.store (j:=25) (word:=count c.q) (ptr:=c.frame) (a:=c.frame+48) e
    (.Regidx 14) (.Regidx 2) 48 rfl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+48)) (alignWrite e (.inr (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+48))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr24))
    (reg14 _ _ ((prepare_read (by decide)).trans val24)) rfl
  have r24 : Recorded c (event c.base 24 (some (c.frame+48,8))) m24 m25 := by
    apply h24.recorded
    change event c.base 24 ((m24.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr24]; rfl
  have src25 : m25.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m25,m24,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m23,sp,state,req,bytes]
  have ex25 := Observed.RISCV64.execute_addi (prepared c.base 25 m25) _ (.Regidx 11) (.Regidx 12) 32 _
    (reg11 _ _ ((prepare_read (by decide)).trans src25)) (put12 _ _)
  let m26 := advanceRegister c.base 25 m25 .x12 (c.request+32)
  obtain ⟨h25,l26⟩ := l25.writeReg (j:=26) e .x12 (c.request+32) rfl (by decide) rfl ex25
  have r25 : Recorded c (event c.base 25) m25 m26 := h25.recorded rfl
  have src26 : m26.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m26,m25,m24,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m23,sp,state,req,bytes]
  have ex26 := Observed.RISCV64.execute_addi (prepared c.base 26 m26) _ (.Regidx 2) (.Regidx 11) 40 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src26)) (put11 _ _)
  let m27 := advanceRegister c.base 26 m26 .x11 (c.frame+40)
  obtain ⟨h26,l27⟩ := l26.writeReg (j:=27) e .x11 (c.frame+40) rfl (by decide) rfl ex26
  have r26 : Recorded c (event c.base 26) m26 m27 := h26.recorded rfl
  let m28 := enterQueue c.base m27
  obtain ⟨h27,stable⟩ := transferQueue e l27
  have r27 : Recorded c (event c.base 27) m27 m28 := h27.recorded rfl
  have atCall : Args c m28 (c.base+50592) (c.base+112) (c.frame+40) (c.request+32) := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · unfold m28; rw [enterQueue,read_put_other _ _ _ _ (by decide),read_put,linkQueue]
    all_goals simp (disch := decide) only [m28,m27,m26,m25,m24,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m23,sp,state,req,bytes]
  have key : m28.mem = (queued c p (marked c p z)).mem :=
    storeEq (storeEq mem (c.frame+40) 0 p) (c.frame+48) (count c.q) p
  have change : Delta p c.rest (spills c p s) m28 :=
    (putTail e (putTail e d 40 (by decide) (by decide) (.inr (.inr (.inr (.inr (.inl rfl)))) : c.writable (c.frame+40)) 0)
      48 (by decide) (by decide) (.inr (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+48)) (count c.q)).same rfl
  have entry := e.queueEntry a f z m28 check stable atCall key
  obtain ⟨v,run,⟨st,pc,status,sp',_,out⟩,foot⟩ := StreamQueue.RISCV64.verified entry
  have delta := change.chain (show Delta p c.enqueue.owned m28 v from foot) (e.queueWrites a f)
  have live : Live c p s v 28 := ⟨stable.trans
    ⟨(fun r h => st.registers r (by cases r <;> first | rfl | contradiction)),st.tags,st.effects,st.cycles,st.choices,st.ordinary⟩,
    keepImage e (ownedChange e delta) (fun _ h => h),pc⟩
  obtain ⟨u,test,ready,eq,stack⟩ := testStatus e live (sp'.trans atCall.2.2.1) status
  refine ⟨u,?_,ready,eq.trans (out.trans (queueEq c.enqueue p key)),stack,delta.same eq⟩
  rw [QueueRun,if_pos ⟨a,f⟩]
  exact ⟨m28,v,r23 (r24 (r25 (r26 (r27 (.done _))))),entry,run,test⟩

end Libp2p.OnStreamWrite.RISCV64
