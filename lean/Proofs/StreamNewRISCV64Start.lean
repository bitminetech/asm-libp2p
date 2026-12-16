import Proofs.StreamNewRISCV64Branch
import Proofs.StreamNewRISCV64Prefix
noncomputable section
namespace Libp2p.StreamNew.RISCV64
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

theorem execute_srli8 (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value >>> (8 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 8 src dst .SRLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_right value
      (Sail.BitVec.extractLsb (8 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value >>> (8 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl


theorem execute_and (s after : Machine) (rs2 rs1 dst : regidx) (x y : BitVec 64)
    (first : (rX_bits rs1).run s = .ok x s) (second : (rX_bits rs2).run s = .ok y s)
    (write : (wX_bits dst (x &&& y)).run s = .ok () after) :
    (execute_RTYPE rs2 rs1 dst .AND).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, run_pure, first, second, write, RETIRE_SUCCESS]

theorem requestAt (e : Boundary c p s) (h : Delta p c.owned s t)
    (i : Nat) (hi : i+8 ≤ 24) :
    loadWord p t (c.request+word i) = loadWord p s (c.request+word i) := by
  apply mapped_equal
  intro j hj
  apply Delta.outside e h (fun _ a => a)
  apply Or.inr; apply Or.inl
  unfold word
  rw [address_offset]
  exact region_contains_offset _ e.requestValid _ (show i+j < 24 by omega)

theorem stateW (_e : Boundary c p s) (i : Nat) (ok : i%8=0) (hi : i+8 ≤ c.q.extent) :
    c.writable (c.state+word i) := .inr (.inr ⟨i,⟨ok,hi⟩,rfl⟩)

theorem connW (e : Boundary c p s) (i : Nat) (ok : i%8=0) (hi : i+8 ≤ 1680) :
    c.writable (c.state+conn c.q+word i) := by
  have fits := e.valid.before
  have a := e.valid.aligned
  have h := stateW e (c.q.connections+c.q.owner*1680 + i) (by omega)
    (fixed e.valid (by omega))
  simpa only [word,BitVec.ofNat_add,BitVec.add_assoc,conn] using h

def middle (c : Call) : List Observation :=
  [event c.base 5 (some (c.request,8)),
   event c.base 6,
   event c.base 7 (some (c.state+conn c.q+1528,8)),
   event c.base 8,
   event c.base 9,
   event c.base 10,
   event c.base 11 (some (c.state+1312,8)),
   event c.base 12 (some (c.frame+40,8)),
   event c.base 13 (some (c.state+1320,8)),
   event c.base 14,
   event c.base 15 (some (c.frame+48,8)),
   event c.base 16,
   event c.base 17 (some (c.frame+56,8)),
   event c.base 18,
   event c.base 19]

theorem middleRun (e : Boundary c p s) (l5 : Live c p s t 5)
    (mem : t.mem = (spills c p s).mem) (sp : t.regs.get? .x2 = some c.frame)
    (state : t.regs.get? .x10 = some c.state) (req : t.regs.get? .x11 = some c.request) (out : t.regs.get? .x12 = some c.actions) :
    ∃ u, SegmentAt c t (middle c) u ∧ Stable p s u ∧
      Args c u (c.base-26592) (c.base+80) (c.frame+40) c.state c.actions ∧ u.mem = (setupMem c p s).mem := by
  let m5 := t
  have limit := extentMin e.valid
  have owner := ownerRange e.valid
  have delta5 : Delta p c.localMem.Contains s m5 := (spillChange e).same mem
  have rd : loadWord p m5 c.request = conn c.q := by
    have own : Delta p c.owned s m5 := by
      intro a away
      exact delta5 a (fun x d => away x (.inl d))
    have b := requestAt e own 0 (by decide)
    rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at b
    exact b.trans e.inputs.connection
  have ptr5 : m5.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,state,req,sp,out,BitVec.add_zero]
  have ok5 : c.readable (c.request) 8 := ⟨rfl,.inr (.inl rfl)⟩
  have read5 : loadWord p m5 (c.request) = conn c.q := by
    exact rd
  let m6 := advanceRegister c.base 5 m5 .x15 (conn c.q)
  obtain ⟨h5,l6⟩ := l5.load (j:=6) (ptr:=c.request) (a:=c.request) (word:=conn c.q) e
    (.Regidx 11) (.Regidx 15) 0 .x15 id rfl ok5 (alignRead e ok5) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans ptr5))
    read5 put15 rfl (by decide) rfl
  have r5 : Recorded c (event c.base 5 (some (c.request,8))) m5 m6 := by
    apply h5.recorded
    change event c.base 5 ((m5.regs.get? .x11).map (fun y => (y + (0#64),8))) = _
    rw [ptr5]; simp
  have lhs6 : m6.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m6,m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,state,req,sp,out,BitVec.add_zero]
  have rhs6 : m6.regs.get? .x15 = some (conn c.q) := by
    simp (disch := decide) only [m6,m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,state,req,sp,out,BitVec.add_zero]
  have ex6 := Observed.RISCV64.execute_add (prepared c.base 6 m6) _ (.Regidx 15) (.Regidx 10) (.Regidx 15) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs6)) (reg15 _ _ ((prepare_read (by decide)).trans rhs6)) (put15 _ _)
  let m7 := advanceRegister c.base 6 m6 .x15 (c.state + conn c.q)
  obtain ⟨h6,l7⟩ := l6.writeReg (j:=7) e .x15 (c.state + conn c.q) rfl (by decide) rfl ex6
  have r6 : Recorded c (event c.base 6) m6 m7 := h6.recorded rfl
  have ptr7 : m7.regs.get? .x15 = some (c.state+conn c.q) := by
    simp (disch := decide) only [m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,state,req,sp,out,BitVec.add_zero]
  have ok7 : c.readable (c.state+conn c.q+1528) 8 := ⟨rfl,.inl (connW e 1528 (by decide) (by decide))⟩
  have read7 : loadWord p m7 (c.state+conn c.q+1528) = c.q.count := by
    have delta7 : Delta p c.localMem.Contains s m7 := delta5.same rfl
    have hv := readFixed e ((conn c.q).toNat+1528) (by omega) delta7
    rw [show c.state + word ((conn c.q).toNat+1528) = c.state+conn c.q+1528 by simp [word, BitVec.ofNat_add,BitVec.add_assoc]] at hv
    exact hv.trans e.inputs.live
  let m8 := advanceRegister c.base 7 m7 .x15 (c.q.count)
  obtain ⟨h7,l8⟩ := l7.load (j:=8) (ptr:=c.state+conn c.q) (a:=c.state+conn c.q+1528) (word:=c.q.count) e
    (.Regidx 15) (.Regidx 15) 1528 .x15 id rfl ok7 (alignRead e ok7) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans ptr7))
    read7 put15 rfl (by decide) rfl
  have r7 : Recorded c (event c.base 7 (some (c.state+conn c.q+1528,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x15).map (fun y => (y + (1528#64),8))) = _
    rw [ptr7]; rfl
  have src8 : m8.regs.get? .x15 = some (c.q.count) := by
    simp (disch := decide) only [m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,state,req,sp,out,BitVec.add_zero]
  have ex8 := execute_srli8 (prepared c.base 8 m8) _ (.Regidx 15) (.Regidx 15) _
    (reg15 _ _ ((prepare_read (by decide)).trans src8)) (put15 _ _)
  let m9 := advanceRegister c.base 8 m8 .x15 ((c.q.count) >>> (8 : Nat))
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x15 ((c.q.count) >>> (8 : Nat)) rfl (by decide) rfl ex8
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  have src9 : m9.regs.get? .x15 = some ((c.q.count >>> (8 : Nat))) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,state,req,sp,out,BitVec.add_zero]
  have ex9 := Observed.RISCV64.execute_addi (prepared c.base 9 m9) _ (.Regidx 15) (.Regidx 15) (-1) _
    (reg15 _ _ ((prepare_read (by decide)).trans src9)) (put15 _ _)
  rw [show sign_extend (m := 64) (-1 : BitVec 12) = (-1 : BitVec 64) from rfl,← BitVec.sub_eq_add_neg] at ex9
  let m10 := advanceRegister c.base 9 m9 .x15 ((c.q.count >>> (8 : Nat))-1)
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x15 ((c.q.count >>> (8 : Nat))-1) rfl (by decide) rfl ex9
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
  have src10 : m10.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,state,req,sp,out,BitVec.add_zero]
  have ex10 := Observed.RISCV64.execute_addi (prepared c.base 10 m10) _ (.Regidx 10) (.Regidx 11) 0 _
    (reg10 _ _ ((prepare_read (by decide)).trans src10)) (put11 _ _)
  let m11 := advanceRegister c.base 10 m10 .x11 (c.state+0#64)
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=11) e .x11 (c.state+0#64) rfl (by decide) rfl ex10
  have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl
  have delta11 : Delta p c.localMem.Contains s m11 := delta5.same rfl
  have ptr11 : m11.regs.get? .x11 = some (c.state) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,state,req,sp,out,BitVec.add_zero]
  have ok11 : c.readable (c.state+1312) 8 := ⟨rfl,.inl (stateW e 1312 rfl (by omega))⟩
  have read11 : loadWord p m11 (c.state+1312) = word c.q.table.offset := by
    exact (readFixed e 1312 (by omega) delta11).trans e.inputs.start
  let m12 := advanceRegister c.base 11 m11 .x13 (word c.q.table.offset)
  obtain ⟨h11,l12⟩ := l11.load (j:=12) (ptr:=c.state) (a:=c.state+1312) (word:=word c.q.table.offset) e
    (.Regidx 11) (.Regidx 13) 1312 .x13 id rfl ok11 (alignRead e ok11) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr11))
    read11 put13 rfl (by decide) rfl
  have r11 : Recorded c (event c.base 11 (some (c.state+1312,8))) m11 m12 := by
    apply h11.recorded
    change event c.base 11 ((m11.regs.get? .x11).map (fun y => (y + (1312#64),8))) = _
    rw [ptr11]; rfl
  have ptr12 : m12.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,state,req,sp,out,BitVec.add_zero]
  have val12 : m12.regs.get? .x13 = some (word c.q.table.offset) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,state,req,sp,out,BitVec.add_zero]
  let m13 := storeAdvanced p c.base 12 m12 (c.frame+40) (word c.q.table.offset)
  obtain ⟨h12,l13⟩ := l12.store (j:=13) (word:=word c.q.table.offset) (ptr:=c.frame) (a:=c.frame+40) e
    (.Regidx 13) (.Regidx 2) 40 rfl (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr12))
    (reg13 _ _ ((prepare_read (by decide)).trans val12)) rfl
  have r12 : Recorded c (event c.base 12 (some (c.frame+40,8))) m12 m13 := by
    apply h12.recorded
    change event c.base 12 ((m12.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [ptr12]; rfl
  have delta13 : Delta p c.localMem.Contains s m13 := Delta.set e delta11 (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40)) (fun _ h => framePart e (i:=40) (by decide) h) (word c.q.table.offset)
  have ptr13 : m13.regs.get? .x11 = some (c.state) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,state,req,sp,out,BitVec.add_zero]
  have ok13 : c.readable (c.state+1320) 8 := ⟨rfl,.inl (stateW e 1320 rfl (by omega))⟩
  have read13 : loadWord p m13 (c.state+1320) = word c.q.streams.heads.length := by
    exact (readFixed e 1320 (by omega) delta13).trans e.inputs.count
  let m14 := advanceRegister c.base 13 m13 .x13 (word c.q.streams.heads.length)
  obtain ⟨h13,l14⟩ := l13.load (j:=14) (ptr:=c.state) (a:=c.state+1320) (word:=word c.q.streams.heads.length) e
    (.Regidx 11) (.Regidx 13) 1320 .x13 id rfl ok13 (alignRead e ok13) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr13))
    read13 put13 rfl (by decide) rfl
  have r13 : Recorded c (event c.base 13 (some (c.state+1320,8))) m13 m14 := by
    apply h13.recorded
    change event c.base 13 ((m13.regs.get? .x11).map (fun y => (y + (1320#64),8))) = _
    rw [ptr13]; rfl
  have lhs14 : m14.regs.get? .x13 = some (word c.q.streams.heads.length) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,state,req,sp,out,BitVec.add_zero]
  have rhs14 : m14.regs.get? .x15 = some (((c.q.count >>> (8 : Nat))-1)) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,state,req,sp,out,BitVec.add_zero]
  have ex14 := execute_and (prepared c.base 14 m14) _ (.Regidx 15) (.Regidx 13) (.Regidx 13) _ _
    (reg13 _ _ ((prepare_read (by decide)).trans lhs14)) (reg15 _ _ ((prepare_read (by decide)).trans rhs14)) (put13 _ _)
  rw [mask e.valid] at ex14
  let m15 := advanceRegister c.base 14 m14 .x13 (word c.q.table.heads.length)
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x13 (word c.q.table.heads.length) rfl (by decide) rfl ex14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  have ptr15 : m15.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,state,req,sp,out,BitVec.add_zero]
  have val15 : m15.regs.get? .x13 = some (word c.q.table.heads.length) := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,state,req,sp,out,BitVec.add_zero]
  let m16 := storeAdvanced p c.base 15 m15 (c.frame+48) (word c.q.table.heads.length)
  obtain ⟨h15,l16⟩ := l15.store (j:=16) (word:=word c.q.table.heads.length) (ptr:=c.frame) (a:=c.frame+48) e
    (.Regidx 13) (.Regidx 2) 48 rfl (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr15))
    (reg13 _ _ ((prepare_read (by decide)).trans val15)) rfl
  have r15 : Recorded c (event c.base 15 (some (c.frame+48,8))) m15 m16 := by
    apply h15.recorded
    change event c.base 15 ((m15.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr15]; rfl
  have ex16 := Observed.RISCV64.execute_addi (prepared c.base 16 m16) _ (.Regidx 0) (.Regidx 13) 368 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 16 m16) = .ok 0#64 _ from rfl) (put13 _ _)
  let m17 := advanceRegister c.base 16 m16 .x13 (368#64)
  obtain ⟨h16,l17⟩ := l16.writeReg (j:=17) e .x13 (368#64) rfl (by decide) rfl ex16
  have r16 : Recorded c (event c.base 16) m16 m17 := h16.recorded rfl
  have ptr17 : m17.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,state,req,sp,out,BitVec.add_zero]
  have val17 : m17.regs.get? .x13 = some (368#64) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,state,req,sp,out,BitVec.add_zero]
  let m18 := storeAdvanced p c.base 17 m17 (c.frame+56) (368)
  obtain ⟨h17,l18⟩ := l17.store (j:=18) (word:=368) (ptr:=c.frame) (a:=c.frame+56) e
    (.Regidx 13) (.Regidx 2) 56 rfl (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) : c.writable (c.frame+56)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) : c.writable (c.frame+56))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr17))
    (reg13 _ _ ((prepare_read (by decide)).trans val17)) rfl
  have r17 : Recorded c (event c.base 17 (some (c.frame+56,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x2).map (fun y => (y + (56#64),8))) = _
    rw [ptr17]; rfl
  have src18 : m18.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,state,req,sp,out,BitVec.add_zero]
  have ex18 := Observed.RISCV64.execute_addi (prepared c.base 18 m18) _ (.Regidx 2) (.Regidx 10) 40 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src18)) (put10 _ _)
  let m19 := advanceRegister c.base 18 m18 .x10 (c.frame+40)
  obtain ⟨h18,l19⟩ := l18.writeReg (j:=19) e .x10 (c.frame+40) rfl (by decide) rfl ex18
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  let m20 := enterLookup c.base m19
  obtain ⟨h19,stable⟩ := transferLookup e l19
  have r19 : Recorded c (event c.base 19) m19 m20 := h19.recorded rfl
  have atCall : Args c m20 (c.base-26592) (c.base+80) (c.frame+40) c.state c.actions := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · unfold m20; rw [enterLookup,read_put_other _ _ _ _ (by decide),read_put,linkLookup]
    all_goals simp (disch := decide) only [m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,state,req,sp,out,BitVec.add_zero]
  refine ⟨m20,r5 (r6 (r7 (r8 (r9 (r10 (r11 (r12 (r13 (r14 (r15 (r16 (r17 (r18 (r19 (.done _))))))))))))))),stable,atCall,?_⟩
  exact storeEq (storeEq (storeEq mem (c.frame+40) (word c.q.table.offset) p) (c.frame+48) (word c.q.table.heads.length) p) (c.frame+56) 368 p

theorem start (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (initial c) u ∧ Stable p s u ∧
      Args c u (c.base-26592) (c.base+80) (c.frame+40) c.state c.actions ∧
      u.mem = (setupMem c p s).mem := by
  obtain ⟨t,a,l,m,sp,x,r,y⟩ := prefixRun e
  obtain ⟨u,z,rest⟩ := middleRun e l m sp x r y
  exact ⟨u,Segment.append a z,rest⟩

end Libp2p.StreamNew.RISCV64
