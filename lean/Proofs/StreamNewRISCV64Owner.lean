import Proofs.StreamNewRISCV64Ready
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
theorem execute_srli32 (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value >>> (32 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 32 src dst .SRLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_right value
      (Sail.BitVec.extractLsb (32 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value >>> (32 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl


theorem execute_slli12 (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value <<< (12 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 12 src dst .SLLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_left value
      (Sail.BitVec.extractLsb (12 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value <<< (12 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl


theorem execute_slli13 (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value <<< (13 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 13 src dst .SLLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_left value
      (Sail.BitVec.extractLsb (13 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value <<< (13 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl


theorem execute_slli27 (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value <<< (27 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 27 src dst .SLLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_left value
      (Sail.BitVec.extractLsb (27 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value <<< (27 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl


theorem shift_extract (value : BitVec 64) :
    (value <<< (27 : Nat)) >>> (32 : Nat) = (value.extractLsb' 5 32).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases small : i < 32
  · have inside : 32 + i < 64 := by omega
    have outer : ¬32 + i < 27 := by omega
    have subtract : 32 + i - 27 = 5 + i := by omega
    simp [hi, small, inside, outer, subtract,
      BitVec.getLsbD_eq_getElem (h := show 5 + i < 64 by omega)]
  · have outside : ¬32 + i < 64 := by omega
    simp [small, outside]

def identifyPath (c : Call) : List Observation :=
  [event c.base 23 (some (c.frame+16,8)),
   event c.base 24 (some (c.frame+24,8)),
   event c.base 25,
   event c.base 26 (some (c.request,8)),
   event c.base 27,
   event c.base 28 (some (c.state+1296,8)),
   event c.base 29,
   event c.base 30,
   event c.base 31,
   event c.base 32,
   event c.base 33,
   event c.base 34,
   event c.base 35,
   event c.base 36]

theorem identify (e : Boundary c p s) (l23 : Live c p s t 23)
    (mem : t.mem = (checked c p s).mem)
    (sp : t.regs.get? .x2 = some (c.frame))
    (slotR : t.regs.get? .x13 = some (slot c.q)) :
    ∃ u, SegmentAt c t (identifyPath c) u ∧ Live c p s u 37 ∧
      u.mem = (checked c p s).mem ∧
      u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x11 = some (c.request) ∧
      u.regs.get? .x13 = some (slot c.q) ∧
      u.regs.get? .x16 = some (c.row) ∧
      u.regs.get? .x17 = some (c.state+conn c.q) ∧
      u.regs.get? .x14 = some (word c.q.owner) := by
  let m23 := t
  have f : Ready c p s t := (ready e).same mem
  have lim := extentMin e.valid
  have rng := ownerRange e.valid
  have ptr23 : m23.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m23,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,slotR,BitVec.add_zero]
  have ok23 : c.readable (c.frame+16) 8  := ⟨rfl,.inl (.inl (.inr (.inl rfl)) : c.writable (c.frame+16))⟩
  have read23 : loadWord p m23 (c.frame+16) = c.state := by
    exact keep16 e f.rest
  let m24 := advanceRegister c.base 23 m23 .x10 (c.state)
  obtain ⟨h23,l24⟩ := l23.load (j:=24) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok23 (alignRead e ok23) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr23))
    read23 put10 rfl (by decide) rfl
  have r23 : Recorded c (event c.base 23 (some (c.frame+16,8))) m23 m24 := by
    apply h23.recorded
    change event c.base 23 ((m23.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr23]; rfl
  have ptr24 : m24.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m24,m23,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,slotR,BitVec.add_zero]
  have ok24 : c.readable (c.frame+24) 8  := ⟨rfl,.inl (.inl (.inr (.inr (.inl rfl))) : c.writable (c.frame+24))⟩
  have read24 : loadWord p m24 (c.frame+24) = c.request := by
    exact keep24 e f.rest
  let m25 := advanceRegister c.base 24 m24 .x11 (c.request)
  obtain ⟨h24,l25⟩ := l24.load (j:=25) (ptr:=c.frame) (a:=c.frame+24) (word:=c.request) e
    (.Regidx 2) (.Regidx 11) 24 .x11 id rfl ok24 (alignRead e ok24) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr24))
    read24 put11 rfl (by decide) rfl
  have r24 : Recorded c (event c.base 24 (some (c.frame+24,8))) m24 m25 := by
    apply h24.recorded
    change event c.base 24 ((m24.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr24]; rfl
  have lhs25 : m25.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,slotR,BitVec.add_zero]
  have rhs25 : m25.regs.get? .x13 = some (slot c.q) := by
    simp (disch := decide) only [m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,slotR,BitVec.add_zero]
  have ex25 := Observed.RISCV64.execute_add (prepared c.base 25 m25) _ (.Regidx 13) (.Regidx 10) (.Regidx 16) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs25)) (reg13 _ _ ((prepare_read (by decide)).trans rhs25)) (put16 _ _)
  let m26 := advanceRegister c.base 25 m25 .x16 (c.row)
  obtain ⟨h25,l26⟩ := l25.writeReg (j:=26) e .x16 (c.row) rfl (by decide) rfl ex25
  have r25 : Recorded c (event c.base 25) m25 m26 := h25.recorded rfl
  have ptr26 : m26.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m26,m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,slotR,BitVec.add_zero]
  have ok26 : c.readable (c.request) 8 := ⟨rfl,.inr (.inl rfl)⟩
  have read26 : loadWord p m26 (c.request) = conn c.q := by
    have a := readArg e f.rest 0 (by decide)
    rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at a
    exact a.trans e.inputs.connection
  let m27 := advanceRegister c.base 26 m26 .x14 (conn c.q)
  obtain ⟨h26,l27⟩ := l26.load (j:=27) (ptr:=c.request) (a:=c.request) (word:=conn c.q) e
    (.Regidx 11) (.Regidx 14) 0 .x14 id rfl ok26 (alignRead e ok26) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans ptr26))
    read26 put14 rfl (by decide) rfl
  have r26 : Recorded c (event c.base 26 (some (c.request,8))) m26 m27 := by
    apply h26.recorded
    change event c.base 26 ((m26.regs.get? .x11).map (fun y => (y + (0#64),8))) = _
    rw [ptr26]; simp
  have lhs27 : m27.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,slotR,BitVec.add_zero]
  have rhs27 : m27.regs.get? .x14 = some (conn c.q) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,slotR,BitVec.add_zero]
  have ex27 := Observed.RISCV64.execute_add (prepared c.base 27 m27) _ (.Regidx 14) (.Regidx 10) (.Regidx 17) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs27)) (reg14 _ _ ((prepare_read (by decide)).trans rhs27)) (put17 _ _)
  let m28 := advanceRegister c.base 27 m27 .x17 (c.state + conn c.q)
  obtain ⟨h27,l28⟩ := l27.writeReg (j:=28) e .x17 (c.state + conn c.q) rfl (by decide) rfl ex27
  have r27 : Recorded c (event c.base 27) m27 m28 := h27.recorded rfl
  have ptr28 : m28.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m28,m27,m26,m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,slotR,BitVec.add_zero]
  have ok28 : c.readable (c.state+1296) 8 := ⟨rfl,.inl (stateW e 1296 rfl (by omega))⟩
  have read28 : loadWord p m28 (c.state+1296) = word c.q.connections := by
    exact (f.fixedRead 1296 (by omega)).trans e.inputs.base
  let m29 := advanceRegister c.base 28 m28 .x15 (word c.q.connections)
  obtain ⟨h28,l29⟩ := l28.load (j:=29) (ptr:=c.state) (a:=c.state+1296) (word:=word c.q.connections) e
    (.Regidx 10) (.Regidx 15) 1296 .x15 id rfl ok28 (alignRead e ok28) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr28))
    read28 put15 rfl (by decide) rfl
  have r28 : Recorded c (event c.base 28 (some (c.state+1296,8))) m28 m29 := by
    apply h28.recorded
    change event c.base 28 ((m28.regs.get? .x10).map (fun y => (y + (1296#64),8))) = _
    rw [ptr28]; rfl
  have lhs29 : m29.regs.get? .x14 = some (conn c.q) := by
    simp (disch := decide) only [m29,m28,m27,m26,m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,slotR,BitVec.add_zero]
  have rhs29 : m29.regs.get? .x15 = some (word c.q.connections) := by
    simp (disch := decide) only [m29,m28,m27,m26,m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,slotR,BitVec.add_zero]
  have ex29 := Observed.RISCV64.execute_sub (prepared c.base 29 m29) _ (.Regidx 15) (.Regidx 14) (.Regidx 14) _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs29)) (reg15 _ _ ((prepare_read (by decide)).trans rhs29)) (put14 _ _)
  let m30 := advanceRegister c.base 29 m29 .x14 ((conn c.q) - (word c.q.connections))
  obtain ⟨h29,l30⟩ := l29.writeReg (j:=30) e .x14 ((conn c.q) - (word c.q.connections)) rfl (by decide) rfl ex29
  have r29 : Recorded c (event c.base 29) m29 m30 := h29.recorded rfl
  have ex30 := ShellSize.RISCV64.execute_lui (prepared c.base 30 m30) (.Regidx 15) 217 _ (put15 _ _)
  let m31 := advanceRegister c.base 30 m30 .x15 (0xd9000#64)
  obtain ⟨h30,l31⟩ := l30.writeReg (j:=31) e .x15 (0xd9000#64) rfl (by decide) rfl ex30
  have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
  have src31 : m31.regs.get? .x15 = some (0xd9000#64) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,slotR,BitVec.add_zero]
  have ex31 := Observed.RISCV64.execute_addi (prepared c.base 31 m31) _ (.Regidx 15) (.Regidx 15) 4057 _
    (reg15 _ _ ((prepare_read (by decide)).trans src31)) (put15 _ _)
  let m32 := advanceRegister c.base 31 m31 .x15 (888793#64)
  obtain ⟨h31,l32⟩ := l31.writeReg (j:=32) e .x15 (888793#64) rfl (by decide) rfl ex31
  have r31 : Recorded c (event c.base 31) m31 m32 := h31.recorded rfl
  have src32 : m32.regs.get? .x15 = some (888793#64) := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,slotR,BitVec.add_zero]
  have ex32 := execute_slli13 (prepared c.base 32 m32) _ (.Regidx 15) (.Regidx 15) _
    (reg15 _ _ ((prepare_read (by decide)).trans src32)) (put15 _ _)
  let m33 := advanceRegister c.base 32 m32 .x15 (7280992256#64)
  obtain ⟨h32,l33⟩ := l32.writeReg (j:=33) e .x15 (7280992256#64) rfl (by decide) rfl ex32
  have r32 : Recorded c (event c.base 32) m32 m33 := h32.recorded rfl
  have src33 : m33.regs.get? .x15 = some (7280992256#64) := by
    simp (disch := decide) only [m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,slotR,BitVec.add_zero]
  have ex33 := Observed.RISCV64.execute_addi (prepared c.base 33 m33) _ (.Regidx 15) (.Regidx 15) 4018 _
    (reg15 _ _ ((prepare_read (by decide)).trans src33)) (put15 _ _)
  let m34 := advanceRegister c.base 33 m33 .x15 (7280992178#64)
  obtain ⟨h33,l34⟩ := l33.writeReg (j:=34) e .x15 (7280992178#64) rfl (by decide) rfl ex33
  have r33 : Recorded c (event c.base 33) m33 m34 := h33.recorded rfl
  have lhs34 : m34.regs.get? .x14 = some ((conn c.q) - (word c.q.connections)) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,slotR,BitVec.add_zero]
  have rhs34 : m34.regs.get? .x15 = some (7280992178#64) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,slotR,BitVec.add_zero]
  have ex34 := ShellSize.RISCV64.execute_multiply (prepared c.base 34 m34) (.Regidx 14) (.Regidx 15) (.Regidx 14) _ _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs34)) (reg15 _ _ ((prepare_read (by decide)).trans rhs34)) (put14 _ _)
  let m35 := advanceRegister c.base 34 m34 .x14 (((conn c.q) - (word c.q.connections)) * (7280992178#64))
  obtain ⟨h34,l35⟩ := l34.writeReg (j:=35) e .x14 (((conn c.q) - (word c.q.connections)) * (7280992178#64)) rfl (by decide) rfl ex34
  have r34 : Recorded c (event c.base 34) m34 m35 := h34.recorded rfl
  have src35 : m35.regs.get? .x14 = some (((conn c.q) - (word c.q.connections)) * (7280992178#64)) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,slotR,BitVec.add_zero]
  have ex35 := execute_slli27 (prepared c.base 35 m35) _ (.Regidx 14) (.Regidx 14) _
    (reg14 _ _ ((prepare_read (by decide)).trans src35)) (put14 _ _)
  let m36 := advanceRegister c.base 35 m35 .x14 ((((conn c.q) - (word c.q.connections)) * (7280992178#64)) <<< (27 : Nat))
  obtain ⟨h35,l36⟩ := l35.writeReg (j:=36) e .x14 ((((conn c.q) - (word c.q.connections)) * (7280992178#64)) <<< (27 : Nat)) rfl (by decide) rfl ex35
  have r35 : Recorded c (event c.base 35) m35 m36 := h35.recorded rfl
  have src36 : m36.regs.get? .x14 = some ((((conn c.q) - (word c.q.connections)) * (7280992178#64)) <<< (27 : Nat)) := by
    simp (disch := decide) only [m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,slotR,BitVec.add_zero]
  have ex36 := execute_srli32 (prepared c.base 36 m36) _ (.Regidx 14) (.Regidx 14) _
    (reg14 _ _ ((prepare_read (by decide)).trans src36)) (put14 _ _)
  let m37 := advanceRegister c.base 36 m36 .x14 (((((conn c.q) - (word c.q.connections)) * (7280992178#64)) <<< (27 : Nat)) >>> (32 : Nat))
  obtain ⟨h36,l37⟩ := l36.writeReg (j:=37) e .x14 (((((conn c.q) - (word c.q.connections)) * (7280992178#64)) <<< (27 : Nat)) >>> (32 : Nat)) rfl (by decide) rfl ex36
  have r36 : Recorded c (event c.base 36) m36 m37 := h36.recorded rfl
  refine ⟨m37,r23 (r24 (r25 (r26 (r27 (r28 (r29 (r30 (r31 (r32 (r33 (r34 (r35 (r36 (.done _)))))))))))))),l37,mem,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [shift_extract,ownerIndex e.valid,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,slotR,BitVec.add_zero]

end Libp2p.StreamNew.RISCV64
