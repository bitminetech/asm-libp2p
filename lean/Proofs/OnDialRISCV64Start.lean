import Proofs.OnDialRISCV64Branch
import Proofs.OnDialRISCV64Prefix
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



theorem shiftMode (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst (value <<< 10)).run s = .ok () after) :
    (execute_SHIFTIOP 10 src dst .SLLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_left value
      (Sail.BitVec.extractLsb (10 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = value <<< 10 := by rfl
  erw [bits]
  erw [write]
  rfl

theorem requestAt (e : Boundary c p s) (h : Delta p c.owned s t)
    (i : Nat) (hi : i+8 ≤ 128) :
    loadWord p t (c.request+word i) = loadWord p s (c.request+word i) := by
  apply mapped_equal
  intro j hj
  apply Delta.outside e h (fun _ a => a)
  apply Or.inr; apply Or.inl
  unfold word
  rw [address_offset]
  exact region_contains_offset _ e.requestValid _ (show i+j < 128 by omega)

theorem clockAt (e : Boundary c p s) (h : Delta p c.localMem.Contains s t) :
    loadWord p t c.clock = c.q.allocation.now := by
  refine Eq.trans ?_ e.inputs.time
  apply mapped_equal
  intro j hj
  apply Delta.outside e h (fun _ a => .inl a)
  exact .inr (.inr (.inl (region_contains_offset _ e.timeValid _ hj)))

def stage (c : Call) : List Observation :=
  [event c.base 5 (some (c.clock,8)),event c.base 6 (some (c.request+112,8)),event c.base 7,event c.base 8,event c.base 9 (some (c.frame+40,8)),event c.base 10 (some (c.frame+48,8)),event c.base 11,event c.base 12,event c.base 13]

theorem enter (e : Boundary c p s) (l : Live c p s t 5) (m : t.mem = (spills c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) (state : t.regs.get? .x10 = some c.state)
    (reqPtr : t.regs.get? .x11 = some c.request) (clk : t.regs.get? .x13 = some c.clock) :
    ∃ u, SegmentAt c t (stage c) u ∧ Stable p s u ∧
      Args c u (c.base+55936) (c.base+56) c.state (c.frame+40) (c.frame+56) ∧
      u.mem = (setupMem c p s).mem := by
  let m5 := t
  have l5 := l
  have ptr5 : m5.regs.get? .x13 = some (c.clock) := by
    simp (disch := decide) only [m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,sp,state,clk,reqPtr,BitVec.add_zero]
  have ok5 : c.readable (c.clock) 8 := ⟨rfl,.inr (.inl rfl)⟩
  have read5 : loadWord p m5 (c.clock) = c.q.allocation.now := by
    exact clockAt e ((spillChange e).same m)
  let m6 := advanceRegister c.base 5 m5 .x14 (c.q.allocation.now)
  obtain ⟨h5,l6⟩ := l5.load (j:=6) (ptr:=(c.clock)) (a:=c.clock) (word:=c.q.allocation.now) e
    (.Regidx 13) (.Regidx 14) 0 .x14 id rfl ok5 (alignRead e ok5) (BitVec.add_zero _)
    (reg13 _ _ ((prepare_read (by decide)).trans ptr5))
    read5 put14 rfl (by decide) rfl
  have r5 : Recorded c (event c.base 5 (some (c.clock,8))) m5 m6 := by
    apply h5.recorded
    change event c.base 5 ((m5.regs.get? .x13).map (fun y => (y + (0#64),8))) = _
    rw [ptr5]; simp
  have ptr6 : m6.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,sp,state,clk,reqPtr,BitVec.add_zero]
  have ok6 : c.readable (c.request+112) 8 := ⟨rfl,.inr (.inr (.inl ⟨112,by decide,by decide,rfl⟩))⟩
  have read6 : loadWord p m6 (c.request+112) = c.q.transport := by
    exact (requestAt e (((spillChange e).same m).widen (fun _ z => .inl z)) 112 (by decide)).trans e.inputs.transport
  let m7 := advanceRegister c.base 6 m6 .x15 (c.q.transport)
  obtain ⟨h6,l7⟩ := l6.load (j:=7) (ptr:=(c.request)) (a:=c.request+112) (word:=c.q.transport) e
    (.Regidx 11) (.Regidx 15) 112 .x15 id rfl ok6 (alignRead e ok6) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr6))
    read6 put15 rfl (by decide) rfl
  have r6 : Recorded c (event c.base 6 (some (c.request+112,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x11).map (fun y => (y + (112#64),8))) = _
    rw [ptr6]; rfl
  have src7 : m7.regs.get? .x15 = some (c.q.transport) := by
    simp (disch := decide) only [m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,sp,state,clk,reqPtr,BitVec.add_zero]
  have ex7 := shiftMode (prepared c.base 7 m7) _ (.Regidx 15) (.Regidx 15) (c.q.transport)
    (reg15 _ _ ((prepare_read (by decide)).trans src7)) (put15 _ _)
  let m8 := advanceRegister c.base 7 m7 .x15 ((c.q.transport) <<< 10)
  obtain ⟨h7,l8⟩ := l7.writeReg (j:=8) e .x15 ((c.q.transport) <<< 10) rfl (by decide) rfl ex7
  have r7 : Recorded c (event c.base 7) m7 m8 := h7.recorded rfl
  have src8 : m8.regs.get? .x15 = some ((c.q.transport <<< 10)) := by
    simp (disch := decide) only [m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,sp,state,clk,reqPtr,BitVec.add_zero]
  have ex8 := Observed.RISCV64.execute_addi (prepared c.base 8 m8) _ (.Regidx 15) (.Regidx 15) 1 _
    (reg15 _ _ ((prepare_read (by decide)).trans src8)) (put15 _ _)
  let m9 := advanceRegister c.base 8 m8 .x15 ((c.q.transport <<< 10)+1)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x15 ((c.q.transport <<< 10)+1) rfl (by decide) rfl ex8
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  have ptr9 : m9.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,sp,state,clk,reqPtr,BitVec.add_zero]
  have val9 : m9.regs.get? .x15 = some (c.q.allocation.flags) := by
    rw [e.valid.outbound,flags]
    simp (disch := decide) only [m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,sp,state,clk,reqPtr,BitVec.add_zero]
  let m10 := storeAdvanced p c.base 9 m9 (c.frame+40) (c.q.allocation.flags)
  obtain ⟨h9,l10⟩ := l9.store (j:=10) (word:=c.q.allocation.flags) (ptr:=c.frame) (a:=c.frame+40) e
    (.Regidx 15) (.Regidx 2) 40 rfl (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr9))
    (reg15 _ _ ((prepare_read (by decide)).trans val9)) rfl
  have r9 : Recorded c (event c.base 9 (some (c.frame+40,8))) m9 m10 := by
    apply h9.recorded
    change event c.base 9 ((m9.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [ptr9]; rfl
  have ptr10 : m10.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,sp,state,clk,reqPtr,BitVec.add_zero]
  have val10 : m10.regs.get? .x14 = some (c.q.allocation.now) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,sp,state,clk,reqPtr,BitVec.add_zero]
  let m11 := storeAdvanced p c.base 10 m10 (c.frame+48) (c.q.allocation.now)
  obtain ⟨h10,l11⟩ := l10.store (j:=11) (word:=c.q.allocation.now) (ptr:=c.frame) (a:=c.frame+48) e
    (.Regidx 14) (.Regidx 2) 48 rfl (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr10))
    (reg14 _ _ ((prepare_read (by decide)).trans val10)) rfl
  have r10 : Recorded c (event c.base 10 (some (c.frame+48,8))) m10 m11 := by
    apply h10.recorded
    change event c.base 10 ((m10.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr10]; rfl
  have src11 : m11.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,sp,state,clk,reqPtr,BitVec.add_zero]
  have ex11 := Observed.RISCV64.execute_addi (prepared c.base 11 m11) _ (.Regidx 2) (.Regidx 11) 40 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src11)) (put11 _ _)
  let m12 := advanceRegister c.base 11 m11 .x11 (c.frame+40)
  obtain ⟨h11,l12⟩ := l11.writeReg (j:=12) e .x11 (c.frame+40) rfl (by decide) rfl ex11
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  have src12 : m12.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,sp,state,clk,reqPtr,BitVec.add_zero]
  have ex12 := Observed.RISCV64.execute_addi (prepared c.base 12 m12) _ (.Regidx 2) (.Regidx 12) 56 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src12)) (put12 _ _)
  let m13 := advanceRegister c.base 12 m12 .x12 (c.frame+56)
  obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x12 (c.frame+56) rfl (by decide) rfl ex12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl

  let m14 := enterAlloc c.base m13
  obtain ⟨h13,stable⟩ := transferAlloc e l13
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  refine ⟨m14,r5 (r6 (r7 (r8 (r9 (r10 (r11 (r12 (r13 (.done _))))))))),stable,⟨read_put _ _ _,?_,?_,?_,?_,?_⟩,?_⟩
  · change (enterAlloc c.base m13).regs.get? .x1 = _
    rw [enterAlloc,read_put_other _ _ _ _ (by decide),read_put,linkAlloc]
  · simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,sp,state,clk,reqPtr,BitVec.add_zero]
  · simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,sp,state,clk,reqPtr,BitVec.add_zero]
  · simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,sp,state,clk,reqPtr,BitVec.add_zero]
  · simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,sp,state,clk,reqPtr,BitVec.add_zero]
  · exact storeEq (storeEq m (c.frame+40) c.q.allocation.flags p) (c.frame+48) c.q.allocation.now p

theorem startRun (e : Boundary c p s) :
    ∃ u, SegmentAt c s (startPath c) u ∧ Stable p s u ∧ ConnNew.RISCV64.Boundary c.alloc p u ∧
      u.mem = (setupMem c p s).mem := by
  obtain ⟨t,pre,l,m,sp,st,clk,reqPtr⟩ := prefixRun e
  obtain ⟨u,seg,stable,args,mem⟩ := enter e l m sp st reqPtr clk
  exact ⟨u,Segment.append pre seg,stable,e.allocEntry u stable args mem,mem⟩

end Libp2p.OnDial.RISCV64
