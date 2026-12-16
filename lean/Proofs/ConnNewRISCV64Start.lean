import Proofs.ConnNewRISCV64Prefix
noncomputable section
namespace Libp2p.ConnNew.RISCV64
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


open SeenFind (AtByte)

def middle (c : Call) : List Observation :=
  [event c.base 5,
   event c.base 6 (some (c.state+1296,8)),
   event c.base 7 (some (c.frame+40,8)),
   event c.base 8 (some (c.state+1304,8)),
   event c.base 9 (some (c.frame+48,8)),
   event c.base 10,
   event c.base 11 (some (c.frame+56,8)),
   event c.base 12,
   event c.base 13]

theorem middleRun (e : Boundary c p s) (l5 : Live c p s t 5)
    (mem : t.mem = (spills c p s).mem) (sp : t.regs.get? .x2 = some c.frame)
    (state : t.regs.get? .x10 = some c.state) (out : t.regs.get? .x12 = some c.actions) :
    ∃ u, SegmentAt c t (middle c) u ∧ Stable p s u ∧
      Args c u (c.base-73200) (c.base+56) (c.frame+40) c.state c.actions ∧ u.mem = (setupMem c p s).mem := by
  let m5 := t
  have src5 : m5.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,out,sp,BitVec.add_zero]
  have ex5 := Observed.RISCV64.execute_addi (prepared c.base 5 m5) _ (.Regidx 10) (.Regidx 11) 0 _
    (reg10 _ _ ((prepare_read (by decide)).trans src5)) (put11 _ _)
  let m6 := advanceRegister c.base 5 m5 .x11 (c.state+0#64)
  obtain ⟨h5,l6⟩ := l5.writeReg (j:=6) e .x11 (c.state+0#64) rfl (by decide) rfl ex5
  have r5 : Recorded c (event c.base 5) m5 m6 := h5.recorded rfl
  have delta6 : Delta p c.localMem.Contains s m6 := (spillChange e).same (show m6.mem = (spills c p s).mem from mem)
  have ptr6 : m6.regs.get? .x11 = some (c.state) := by
    simp (disch := decide) only [m6,m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,out,sp,BitVec.add_zero]
  have ok6 : c.readable (c.state+1296) 8 := ⟨rfl,.inl (.inr (.inr ⟨1296,HeapAlloc.fixedSlot e.valid.heap rfl (by decide),rfl⟩))⟩
  have read6 : loadWord p m6 (c.state+1296) = word c.q.table.offset := by
    exact (readFixed e 1296 (by decide) delta6).trans e.inputs.start
  let m7 := advanceRegister c.base 6 m6 .x13 (word c.q.table.offset)
  obtain ⟨h6,l7⟩ := l6.load (j:=7) (ptr:=c.state) (a:=c.state+1296) (word:=word c.q.table.offset) e
    (.Regidx 11) (.Regidx 13) 1296 .x13 id rfl ok6 (alignRead e ok6) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr6))
    read6 put13 rfl (by decide) rfl
  have r6 : Recorded c (event c.base 6 (some (c.state+1296,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x11).map (fun y => (y + (1296#64),8))) = _
    rw [ptr6]; rfl
  have ptr7 : m7.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,out,sp,BitVec.add_zero]
  have val7 : m7.regs.get? .x13 = some (word c.q.table.offset) := by
    simp (disch := decide) only [m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,out,sp,BitVec.add_zero]
  let m8 := storeAdvanced p c.base 7 m7 (c.frame+40) (word c.q.table.offset)
  obtain ⟨h7,l8⟩ := l7.store (j:=8) (word:=word c.q.table.offset) (ptr:=c.frame) (a:=c.frame+40) e
    (.Regidx 13) (.Regidx 2) 40 rfl (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr7))
    (reg13 _ _ ((prepare_read (by decide)).trans val7)) rfl
  have r7 : Recorded c (event c.base 7 (some (c.frame+40,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [ptr7]; rfl
  have delta8 : Delta p c.localMem.Contains s m8 := Delta.set e delta6 (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40)) (fun _ h => framePart e (i:=40) (by decide) h) (word c.q.table.offset)
  have ptr8 : m8.regs.get? .x11 = some (c.state) := by
    simp (disch := decide) only [m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,out,sp,BitVec.add_zero]
  have ok8 : c.readable (c.state+1304) 8 := ⟨rfl,.inl (.inr (.inr ⟨1304,HeapAlloc.fixedSlot e.valid.heap rfl (by decide),rfl⟩))⟩
  have read8 : loadWord p m8 (c.state+1304) = word c.q.table.heads.length := by
    exact (readFixed e 1304 (by decide) delta8).trans e.inputs.count
  let m9 := advanceRegister c.base 8 m8 .x13 (word c.q.table.heads.length)
  obtain ⟨h8,l9⟩ := l8.load (j:=9) (ptr:=c.state) (a:=c.state+1304) (word:=word c.q.table.heads.length) e
    (.Regidx 11) (.Regidx 13) 1304 .x13 id rfl ok8 (alignRead e ok8) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr8))
    read8 put13 rfl (by decide) rfl
  have r8 : Recorded c (event c.base 8 (some (c.state+1304,8))) m8 m9 := by
    apply h8.recorded
    change event c.base 8 ((m8.regs.get? .x11).map (fun y => (y + (1304#64),8))) = _
    rw [ptr8]; rfl
  have ptr9 : m9.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,out,sp,BitVec.add_zero]
  have val9 : m9.regs.get? .x13 = some (word c.q.table.heads.length) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,out,sp,BitVec.add_zero]
  let m10 := storeAdvanced p c.base 9 m9 (c.frame+48) (word c.q.table.heads.length)
  obtain ⟨h9,l10⟩ := l9.store (j:=10) (word:=word c.q.table.heads.length) (ptr:=c.frame) (a:=c.frame+48) e
    (.Regidx 13) (.Regidx 2) 48 rfl (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr9))
    (reg13 _ _ ((prepare_read (by decide)).trans val9)) rfl
  have r9 : Recorded c (event c.base 9 (some (c.frame+48,8))) m9 m10 := by
    apply h9.recorded
    change event c.base 9 ((m9.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr9]; rfl
  have ex10 := Observed.RISCV64.execute_addi (prepared c.base 10 m10) _ (.Regidx 0) (.Regidx 13) 1680 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 10 m10) = .ok 0#64 _ from rfl) (put13 _ _)
  let m11 := advanceRegister c.base 10 m10 .x13 (1680#64)
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=11) e .x13 (1680#64) rfl (by decide) rfl ex10
  have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl
  have ptr11 : m11.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,out,sp,BitVec.add_zero]
  have val11 : m11.regs.get? .x13 = some (1680#64) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,out,sp,BitVec.add_zero]
  let m12 := storeAdvanced p c.base 11 m11 (c.frame+56) (1680#64)
  obtain ⟨h11,l12⟩ := l11.store (j:=12) (word:=1680#64) (ptr:=c.frame) (a:=c.frame+56) e
    (.Regidx 13) (.Regidx 2) 56 rfl (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) : c.writable (c.frame+56)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) : c.writable (c.frame+56))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr11))
    (reg13 _ _ ((prepare_read (by decide)).trans val11)) rfl
  have r11 : Recorded c (event c.base 11 (some (c.frame+56,8))) m11 m12 := by
    apply h11.recorded
    change event c.base 11 ((m11.regs.get? .x2).map (fun y => (y + (56#64),8))) = _
    rw [ptr11]; rfl
  have src12 : m12.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,out,sp,BitVec.add_zero]
  have ex12 := Observed.RISCV64.execute_addi (prepared c.base 12 m12) _ (.Regidx 2) (.Regidx 10) 40 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src12)) (put10 _ _)
  let m13 := advanceRegister c.base 12 m12 .x10 (c.frame+40)
  obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x10 (c.frame+40) rfl (by decide) rfl ex12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
  let m14 := enterLookup c.base m13
  obtain ⟨h13,stable⟩ := transferLookup e l13
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  have atCall : Args c m14 (c.base-73200) (c.base+56) (c.frame+40) c.state c.actions := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · unfold m14; rw [enterLookup,read_put_other _ _ _ _ (by decide),read_put,linkLookup]
    all_goals simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,out,sp,BitVec.add_zero]
  refine ⟨m14,r5 (r6 (r7 (r8 (r9 (r10 (r11 (r12 (r13 (.done _))))))))),stable,atCall,?_⟩
  exact storeEq (storeEq (storeEq mem (c.frame+40) (word c.q.table.offset) p) (c.frame+48) (word c.q.table.heads.length) p) (c.frame+56) 1680 p

theorem start (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (initial c) u ∧ Stable p s u ∧
      Args c u (c.base-73200) (c.base+56) (c.frame+40) c.state c.actions ∧
      u.mem = (setupMem c p s).mem := by
  obtain ⟨t,a,l,m,sp,x,y⟩ := prefixRun e
  obtain ⟨u,z,rest⟩ := middleRun e l m sp x y
  exact ⟨u,Segment.append a z,rest⟩

end Libp2p.ConnNew.RISCV64
