import Proofs.OnStreamWriteRISCV64Lookup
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

def limitPath (c : Call) : List Observation :=
  [event c.base 16 (some (c.request+16,8)),
   event c.base 17 (some (c.frame+64,8)),
   event c.base 18 (some (c.request+24,8)),
   event c.base 19 (some (c.state+word (selected c.q)+104,8)),
   event c.base 20,
   event c.base 21 (some (c.state+720,8)),
   event c.base 22]

theorem testLimit (e : Boundary c p s) (l16 : Live c p s t 16) (sp : t.regs.get? .x2 = some c.frame)
    (state : t.regs.get? .x10 = some c.state) (req : t.regs.get? .x11 = some c.request)
    (ptr : t.regs.get? .x13 = some (c.state+word (selected c.q))) (check : CheckMem c p s t) (a : Active c.q) :
    ∃ u, SegmentAt c t (limitPath c) u ∧ Live c p s u (if limit c.q < total c.q then 29 else 23) ∧
      u.mem = (marked c p t).mem ∧ u.regs.get? .x2 = some c.frame ∧
      u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some c.request ∧
      u.regs.get? .x14 = some (count c.q) := by
  let m16 := t
  have ptr16 : m16.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m16,sp,state,req,ptr]
  have ok16 : c.readable (c.request+16) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inl rfl)))))⟩
  have read16 : loadWord p m16 (c.request+16) = c.q.row.handle := by
    exact (readField e (checkWork e check) (.inl rfl)).trans e.inputs.1.1
  let m17 := advanceRegister c.base 16 m16 .x14 (c.q.row.handle)
  obtain ⟨h16,l17⟩ := l16.load (j:=17) (ptr:=c.request) (a:=c.request+16) (word:=c.q.row.handle) e
    (.Regidx 11) (.Regidx 14) 16 .x14 id rfl ok16 (alignRead e ok16) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr16))
    read16 put14 rfl (by decide) rfl
  have r16 : Recorded c (event c.base 16 (some (c.request+16,8))) m16 m17 := by
    apply h16.recorded
    change event c.base 16 ((m16.regs.get? .x11).map (fun y => (y + (16#64),8))) = _
    rw [ptr16]; rfl
  have ptr17 : m17.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m17,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m16,sp,state,req,ptr]
  have val17 : m17.regs.get? .x14 = some (c.q.row.handle) := by
    simp (disch := decide) only [m17,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m16,sp,state,req,ptr]
  let m18 := storeAdvanced p c.base 17 m17 (c.frame+64) (c.q.row.handle)
  obtain ⟨h17,l18⟩ := l17.store (j:=18) (word:=c.q.row.handle) (ptr:=c.frame) (a:=c.frame+64) e
    (.Regidx 14) (.Regidx 2) 64 rfl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+64)) (alignWrite e (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+64))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr17))
    (reg14 _ _ ((prepare_read (by decide)).trans val17)) rfl
  have r17 : Recorded c (event c.base 17 (some (c.frame+64,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x2).map (fun y => (y + (64#64),8))) = _
    rw [ptr17]; rfl
  have work : Delta p c.work s m18 :=
    (Delta.word e (checkWork e check) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+64))
      (fun i hi => .inl (stackWord e (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+64)) i hi)) c.q.row.handle).same rfl
  have ptr18 : m18.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m18,m17,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m16,sp,state,req,ptr]
  have ok18 : c.readable (c.request+24) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))⟩
  have read18 : loadWord p m18 (c.request+24) = count c.q := by
    exact (readField e work (.inr (.inl rfl))).trans e.inputs.2.1
  let m19 := advanceRegister c.base 18 m18 .x14 (count c.q)
  obtain ⟨h18,l19⟩ := l18.load (j:=19) (ptr:=c.request) (a:=c.request+24) (word:=count c.q) e
    (.Regidx 11) (.Regidx 14) 24 .x14 id rfl ok18 (alignRead e ok18) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr18))
    read18 put14 rfl (by decide) rfl
  have r18 : Recorded c (event c.base 18 (some (c.request+24,8))) m18 m19 := by
    apply h18.recorded
    change event c.base 18 ((m18.regs.get? .x11).map (fun y => (y + (24#64),8))) = _
    rw [ptr18]; rfl
  have ptr19 : m19.regs.get? .x13 = some (c.state+word (selected c.q)) := by
    simp (disch := decide) only [m19,m18,m17,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m16,sp,state,req,ptr]
  have ok19 : c.readable (c.state+word (selected c.q)+104) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))⟩
  have read19 : loadWord p m19 (c.state+word (selected c.q)+104) = pending c.q := by
    exact (readField e work (.inr (.inr (.inr (.inl rfl))))).trans (e.inputs.2.2.2 a)
  let m20 := advanceRegister c.base 19 m19 .x15 (pending c.q)
  obtain ⟨h19,l20⟩ := l19.load (j:=20) (ptr:=c.state+word (selected c.q)) (a:=c.state+word (selected c.q)+104) (word:=pending c.q) e
    (.Regidx 13) (.Regidx 15) 104 .x15 id rfl ok19 (alignRead e ok19) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr19))
    read19 put15 rfl (by decide) rfl
  have r19 : Recorded c (event c.base 19 (some (c.state+word (selected c.q)+104,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x13).map (fun y => (y + (104#64),8))) = _
    rw [ptr19]; rfl
  have lhs20 : m20.regs.get? .x15 = some (pending c.q) := by
    simp (disch := decide) only [m20,m19,m18,m17,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m16,sp,state,req,ptr]
  have rhs20 : m20.regs.get? .x14 = some (count c.q) := by
    simp (disch := decide) only [m20,m19,m18,m17,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m16,sp,state,req,ptr]
  have ex20 := Observed.RISCV64.execute_add (prepared c.base 20 m20) _ (.Regidx 14) (.Regidx 15) (.Regidx 15) _ _
    (reg15 _ _ ((prepare_read (by decide)).trans lhs20)) (reg14 _ _ ((prepare_read (by decide)).trans rhs20)) (put15 _ _)
  let m21 := advanceRegister c.base 20 m20 .x15 (total c.q)
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x15 (total c.q) rfl (by decide) rfl ex20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
  have ptr21 : m21.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m21,m20,m19,m18,m17,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m16,sp,state,req,ptr]
  have ok21 : c.readable (c.state+720) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (rfl)))))))))⟩
  have read21 : loadWord p m21 (c.state+720) = limit c.q := by
    exact (readField e work (.inr (.inr (.inr (.inr rfl))))).trans e.inputs.2.2.1
  let m22 := advanceRegister c.base 21 m21 .x16 (limit c.q)
  obtain ⟨h21,l22⟩ := l21.load (j:=22) (ptr:=c.state) (a:=c.state+720) (word:=limit c.q) e
    (.Regidx 10) (.Regidx 16) 720 .x16 id rfl ok21 (alignRead e ok21) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr21))
    read21 put16 rfl (by decide) rfl
  have r21 : Recorded c (event c.base 21 (some (c.state+720,8))) m21 m22 := by
    apply h21.recorded
    change event c.base 21 ((m21.regs.get? .x10).map (fun y => (y + (720#64),8))) = _
    rw [ptr21]; rfl
  have branchVal22 : m22.regs.get? .x16 = some (limit c.q) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m16,sp,state,req,ptr]
  have sumVal : m22.regs.get? .x15 = some (total c.q) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m16,sp,state,req,ptr]
  let m23 := go c.base 22 29 m22 (limit c.q < total c.q)
  obtain ⟨h22,l23⟩ := l22.choose (j:=29) (k:=23) e rfl (limit c.q < total c.q)
    (branch22 e l22 branchVal22 sumVal)
  have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl
  refine ⟨m23,r16 (r17 (r18 (r19 (r20 (r21 (r22 (.done _))))))),l23,(go_mem _ _ _ _ _).trans rfl,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [go_other,m23,m22,m21,m20,m19,m18,m17,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m16,sp,state,req,ptr]

end Libp2p.OnStreamWrite.RISCV64
