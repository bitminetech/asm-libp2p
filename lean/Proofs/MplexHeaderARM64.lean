import Models.MplexHeaderARM64
import Equal.VarintPutARM64
import Proofs.MplexHeader
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.MplexHeader.ARM64

variable [placement : Placement]
open Arm64

theorem spill_return (base : BitVec 64) (s : State)
    (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (s.sp + 18446744073709551584#64) 8 = true)
    (w1 : s.mem.canWrite (s.sp + 18446744073709551584#64 + 8#64) 8 = true) :
    (program base).evalInst instructions[0]! s =
      ((s.setMem ((s.mem.write64 (s.sp + (-32)) (s.readReg64 .x29)).write64
        (s.sp + (-32) + 8) (s.readReg64 .lr))).writeReg64 .sp (s.sp + (-32))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, w0, w1, Memory.writeSized]

theorem branch_writer (base : BitVec 64) (s : State) :
    (s.pc = atSite base 3 →
      (program base).evalInst instructions[3]! s =
        (s.writeReg64 .lr (atSite base 4)).setPC (writer base)) ∧
    (s.pc = atSite base 7 →
      (program base).evalInst instructions[7]! s =
        (s.writeReg64 .lr (atSite base 8)).setPC (writer base)) := by
  constructor
  · intro pc
    change (s.writeReg64 .lr (s.pc + 4)).setPC (s.pc + firstDelta) = _
    rw [pc]
    rw [(call_targets base).1]
    rw [atSite, atSite, BitVec.add_assoc]
    rfl
  · intro pc
    change (s.writeReg64 .lr (s.pc + 4)).setPC (s.pc + secondDelta) = _
    rw [pc]
    rw [(call_targets base).2]
    rw [atSite, atSite, BitVec.add_assoc]
    rfl

theorem set_frame_pointer (base : BitVec 64) (s : State) :
    (program base).evalInst instructions[1]! s = (s.writeReg64 .x29 s.sp).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, execAddSubImm, State.readReg, State.writeReg, evalAddSub, AddWithCarry64]
  rfl

theorem spill_arguments (base : BitVec 64) (s : State)
    (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (s.sp + 16#64) 8 = true)
    (w1 : s.mem.canWrite (s.sp + 16#64 + 8#64) 8 = true) :
    (program base).evalInst instructions[2]! s =
      (s.setMem ((s.mem.write64 (s.sp + 16#64) (s.readReg64 .x0)).write64
        (s.sp + 16#64 + 8#64) (s.readReg64 .x1))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, w0, w1, Memory.writeSized]

theorem restore_arguments (base : BitVec 64) (s : State)
    (aligned : s.spAligned = true)
    (r0 : s.mem.canRead (s.sp + 16#64) 8 = true)
    (r1 : s.mem.canRead (s.sp + 16#64 + 8#64) 8 = true) :
    (program base).evalInst instructions[4]! s =
      ((s.writeReg64 .x0 (s.mem.read64 (s.sp + 16#64))).writeReg64 .x1
        (s.mem.read64 (s.sp + 16#64 + 8#64))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, r0, r1, Memory.readSized,
    State.writeReg]

theorem offset_arguments (base : BitVec 64) (s : State) :
    (program base).evalInst instructions[5]! s =
      (s.writeReg64 .x0 (s.readReg64 .x0 + 8#64)).advancePC ∧
    (program base).evalInst instructions[6]! s =
      (s.writeReg64 .x1 (s.readReg64 .x1 + 24#64)).advancePC := by
  constructor <;> simp [instructions, Program.evalInst, execInstWithSvc, execAddSubImm, State.readReg, State.writeReg, evalAddSub, AddWithCarry64]
  all_goals
    rw [BitVec.setWidth_add _ _ (by decide)]
    simp [BitVec.add_comm]

theorem restore_return (base : BitVec 64) (s : State)
    (aligned : s.spAligned = true)
    (r0 : s.mem.canRead s.sp 8 = true)
    (r1 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    (program base).evalInst instructions[8]! s =
      (((s.writeReg64 .sp (s.sp + 32#64)).writeReg64 .x29 (s.mem.read64 s.sp)).writeReg64 .lr
        (s.mem.read64 (s.sp + 8#64))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, r0, r1, Memory.readSized,
    State.writeReg]

theorem return_to_caller (base : BitVec 64) (s : State) :
    (program base).evalInst instructions[9]! s = s.setPC (s.readReg64 .lr) := rfl

def enterStack (s : State) : BitVec 64 :=
  s.sp + 18446744073709551584#64

omit placement in
theorem sp_alignment (s : State) : s.spAligned = true ↔ s.sp.toNat % 16 = 0 := by
  simp only [State.spAligned, beq_iff_eq]
  constructor
  · intro h
    have natural := congrArg BitVec.toNat h
    simpa [BitVec.toNat_and, ← Nat.and_two_pow_sub_one_eq_mod (n := 4)] using natural
  · intro h
    apply BitVec.eq_of_toNat_eq
    simpa [BitVec.toNat_and, ← Nat.and_two_pow_sub_one_eq_mod (n := 4)] using h

omit placement in
theorem enterStack_aligned (s : State) (aligned : s.sp.toNat % 16 = 0) :
    (enterStack s).toNat % 16 = 0 := by
  rw [enterStack, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (show 16 ∣ 2^64 by decide)]
  change (s.sp.toNat + 18446744073709551584) % 16 = 0
  omega

def prologue (base : BitVec 64) (s : State) : State :=
  ((program base).evalInst instructions[2]!
    ((program base).evalInst instructions[1]!
      ((program base).evalInst instructions[0]! s)))

set_option maxRecDepth 4096 in
theorem prefix_effect (base : BitVec 64) (s : State) (aligned : s.sp.toNat % 16 = 0)
    (w0 : s.mem.canWrite (enterStack s) 8 = true)
    (w1 : s.mem.canWrite (enterStack s + 8#64) 8 = true)
    (w2 : ((s.mem.write64 (enterStack s) (s.readReg64 .x29)).write64
      (enterStack s + 8#64) (s.readReg64 .lr)).canWrite (enterStack s + 16#64) 8 = true)
    (w3 : ((s.mem.write64 (enterStack s) (s.readReg64 .x29)).write64
      (enterStack s + 8#64) (s.readReg64 .lr)).canWrite (enterStack s + 16#64 + 8#64) 8 = true) :
    prologue base s =
      let stack := enterStack s
      let savedReturn := (s.mem.write64 stack (s.readReg64 .x29)).write64 (stack + 8#64) (s.readReg64 .lr)
      let savedArgs := (savedReturn.write64 (stack + 16#64) (s.readReg64 .x0)).write64
        (stack + 16#64 + 8#64) (s.readReg64 .x1)
      (((s.setMem savedArgs).writeReg64 .sp stack).writeReg64 .x29 stack).setPC (s.pc + 12#64) := by
  unfold prologue
  rw [spill_return base s ((sp_alignment s).mpr aligned) w0 w1, set_frame_pointer]
  rw [spill_arguments]
  · simp [State.advancePC, State.setPC, State.setMem, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, BitVec.add_assoc, enterStack]
  · apply (sp_alignment _).mpr
    exact enterStack_aligned s aligned
  · simpa [State.readReg64, State.advancePC, State.setPC, State.setMem, State.writeReg64, RegFile.read, RegFile.write, enterStack, BitVec.add_assoc] using w2
  · simpa [State.readReg64, State.advancePC, State.setPC, State.setMem, State.writeReg64, RegFile.read, RegFile.write, enterStack, BitVec.add_assoc] using w3

namespace Memory

def Agree (m n : Arm64.Memory) (address : BitVec 64) (size : Nat) : Prop :=
  ∀ a, Span address size a → m.cells a = n.cells a

omit placement in
theorem Agree.first {m n : Arm64.Memory} {address : BitVec 64} {size : Nat}
    (h : Agree m n address (size + 1)) : m.cells address = n.cells address :=
  h address ⟨0, by omega, BitVec.add_zero _ |>.symm⟩

omit placement in
theorem Agree.tail {m n : Arm64.Memory} {address : BitVec 64} {size : Nat}
    (h : Agree m n address (size + 1)) : Agree m n (address + 1#64) size := by
  intro a member
  exact h a (subspan (offset := 1) (by omega) member)

omit placement in
theorem Agree.read8 {m n : Arm64.Memory} {address : BitVec 64} (h : m.cells address = n.cells address) :
    m.read8 address = n.read8 address := by
  simp only [Arm64.Memory.read8, h]

omit placement in
theorem Agree.allPerm {m n : Arm64.Memory} {address : BitVec 64} {size : Nat}
    (h : Agree m n address size) (p : Option Perm → Bool) :
    m.allPerm p address size = n.allPerm p address size := by
  induction size generalizing address with
  | zero => rfl
  | succ size ih => simp only [Arm64.Memory.allPerm, Arm64.Memory.perm,
      h.first, ih h.tail]

omit placement in
theorem Agree.allNoLazyFree {m n : Arm64.Memory} {address : BitVec 64} {size : Nat}
    (h : Agree m n address size) :
    m.allNoLazyFree address size = n.allNoLazyFree address size := by
  induction size generalizing address with
  | zero => rfl
  | succ size ih => simp only [Arm64.Memory.allNoLazyFree, Arm64.Memory.isLazyFree,
      h.first, ih h.tail]

omit placement in
theorem Agree.canRead {m n : Arm64.Memory} {address : BitVec 64} {size : Nat}
    (h : Agree m n address size) :
    m.canRead address size = n.canRead address size := by
  simp only [Arm64.Memory.canRead, h.allPerm, h.allNoLazyFree]

omit placement in
theorem Agree.canWrite {m n : Arm64.Memory} {address : BitVec 64} {size : Nat}
    (h : Agree m n address size) :
    m.canWrite address size = n.canWrite address size := h.allPerm _

omit placement in
theorem Agree.canExec {m n : Arm64.Memory} {address : BitVec 64} {size : Nat}
    (h : Agree m n address size) :
    m.canExec address size = n.canExec address size := h.allPerm _

omit placement in
theorem Agree.atByte {m n : Arm64.Memory} {address : BitVec 64} {size : Nat}
    (h : Agree m n address size) (i : Fin size) :
    m.read8 (address + BitVec.ofNat 64 i.val) = n.read8 (address + BitVec.ofNat 64 i.val) :=
  Agree.read8 (h _ ⟨i.val, i.isLt, rfl⟩)

omit placement in
theorem Agree.read32 {m n : Arm64.Memory} {address : BitVec 64} (h : Agree m n address 4) :
    m.read32 address = n.read32 address := by
  have byte (i : Nat) (hi : i < 4) := h.atByte ⟨i, hi⟩
  simp only [Arm64.Memory.read32, byte 0 (by decide), byte 1 (by decide), byte 2 (by decide), byte 3 (by decide)]

omit placement in
theorem Agree.read64 {m n : Arm64.Memory} {address : BitVec 64} (h : Agree m n address 8) :
    m.read64 address = n.read64 address := by
  have byte (i : Nat) (hi : i < 8) := h.atByte ⟨i, hi⟩
  simp only [Arm64.Memory.read64, byte 0 (by decide), byte 1 (by decide), byte 2 (by decide), byte 3 (by decide), byte 4 (by decide), byte 5 (by decide), byte 6 (by decide), byte 7 (by decide)]

omit placement in
theorem write64_outside (m : Arm64.Memory) (p v a : BitVec 64)
    (outside : ¬Span p 8 a) : (m.write64 p v).cells a = m.cells a := by
  have apart (i : Nat) (hi : i < 8) : a ≠ p + BitVec.ofNat 64 i :=
    fun hit => outside ⟨i, hi, hit⟩
  simp only [Arm64.Memory.write64, Arm64.Memory.write8,
    if_neg (apart 0 (by decide)), if_neg (apart 1 (by decide)), if_neg (apart 2 (by decide)),
    if_neg (apart 3 (by decide)), if_neg (apart 4 (by decide)), if_neg (apart 5 (by decide)),
    if_neg (apart 6 (by decide)), if_neg (apart 7 (by decide))]

omit placement in
theorem Agree.write64 {m n : Arm64.Memory} {p q value : BitVec 64} {size : Nat}
    (agree : Agree m n q size) (apart : Disjoint q size p 8) : Agree (m.write64 p value) n q size :=
  fun a member => (write64_outside m p value a (apart a member)).trans (agree a member)

omit placement in
theorem Agree.trans {m n o : Arm64.Memory} {p : BitVec 64} {size : Nat}
    (h : Agree m n p size) (k : Agree n o p size) : Agree m o p size :=
  fun a span => (h a span).trans (k a span)

omit placement in
theorem Agree.subspan {m n : Arm64.Memory} {p : BitVec 64} {extent offset size : Nat}
    (h : Agree m n p extent) (fits : offset + size ≤ extent) :
    Agree m n (p + BitVec.ofNat 64 offset) size :=
  fun a member => h a (MplexHeader.subspan fits member)

theorem Agree.loaded {m n : Arm64.Memory} {base : BitVec 64}
    (agree : Agree m n base 40) (source : loaded base n) : loaded base m := by
  intro site
  obtain ⟨aligned, exec, word⟩ := source site
  have state := agree.subspan (offset := 4 * site.val) (size := 4) (by omega)
  exact ⟨aligned, state.canExec.trans exec, state.read32.trans word⟩

omit placement in
theorem Agree.writerImage {m n : Arm64.Memory} {base : BitVec 64}
    (agree : Agree m n base 60) (source : VarintPut.ARM64.HasImage base n) :
    VarintPut.ARM64.HasImage base m := by
  intro site
  obtain ⟨aligned, exec, word⟩ := source site
  have siteBound : site.val < 15 := site.isLt
  have state := agree.subspan (offset := 4 * site.val) (size := 4) (by omega)
  exact ⟨aligned, state.canExec.trans exec, state.read32.trans word⟩

omit placement in
theorem stack_subspan {p a : BitVec 64} (i : Fin 4)
    (member : Span (p + BitVec.ofNat 64 (8 * i.val)) 8 a) : Span p 32 a :=
  MplexHeader.subspan (by omega) member

omit placement in
theorem stack_slot_disjoint (base : BitVec 64) (i j : Fin 4) (distinct : i ≠ j) :
    Disjoint (base + BitVec.ofNat 64 (8 * i.val)) 8 (base + BitVec.ofNat 64 (8 * j.val)) 8 := by
  rintro a ⟨x, hx, ax⟩ ⟨y, hy, ay⟩
  have addresses : base + BitVec.ofNat 64 (8 * i.val + x) =
      base + BitVec.ofNat 64 (8 * j.val + y) := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using ax.symm.trans ay
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp addresses)
  have hi : 8 * i.val + x < 2^64 := by omega
  have hj : 8 * j.val + y < 2^64 := by omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at same
  apply distinct
  exact Fin.ext (by omega)

omit placement in
theorem write8_canRead (m : Arm64.Memory) (p q : BitVec 64) (b : BitVec 8) (n : Nat)
    (grant : m.canRead q n = true) : (m.write8 p b).canRead q n = true := by
  have samePerm (a : BitVec 64) : (m.write8 p b).perm a = m.perm a := by
    by_cases eq : a = p
    · subst a
      simp only [Arm64.Memory.perm, Arm64.Memory.write8, Arm64.Memory.rawPerm]
      cases m.cells p with
      | none => rfl
      | some cell =>
        obtain ⟨permission, byte⟩ := cell
        cases permission <;> rfl
    · simp [Arm64.Memory.perm, Arm64.Memory.write8, eq]
  have noLazy (a : BitVec 64) (h : m.isLazyFree a = false) :
      (m.write8 p b).isLazyFree a = false := by
    by_cases eq : a = p
    · subst a
      simp [Arm64.Memory.isLazyFree, Arm64.Memory.write8, Arm64.Memory.rawPerm]
      cases m.cells p with
      | none => rfl
      | some cell =>
        obtain ⟨permission, byte⟩ := cell
        cases permission <;> rfl
    · simpa [Arm64.Memory.isLazyFree, Arm64.Memory.write8, eq] using h
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    unfold Arm64.Memory.canRead at grant ⊢
    simp only [Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, Bool.and_eq_true,
      Bool.not_eq_true'] at grant ⊢
    obtain ⟨⟨rp, rtail⟩, no, ntail⟩ := grant
    have next := ih (q + 1#64) (by simp [Arm64.Memory.canRead, rtail, ntail])
    simp only [Arm64.Memory.canRead, Bool.and_eq_true] at next
    exact ⟨⟨by rw [samePerm]; exact rp, next.1⟩, noLazy q no, next.2⟩

omit placement in
theorem write64_canRead (m : Arm64.Memory) (p q : BitVec 64) (v : BitVec 64) (n : Nat)
    (grant : m.canRead q n = true) : (m.write64 p v).canRead q n = true := by
  unfold Arm64.Memory.write64
  repeat apply write8_canRead
  exact grant

end Memory

structure StackBoundary (s : State) : Prop where
  aligned : s.sp.toNat % 16 = 0
  readSlot : ∀ i : Fin 4, s.mem.canRead (enterStack s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  writeSlot : ∀ i : Fin 4, s.mem.canWrite (enterStack s + BitVec.ofNat 64 (8 * i.val)) 8 = true

omit placement in
theorem stack_writes_frame {s : State} {m : Arm64.Memory}
    {a : BitVec 64} {n : Nat} (separate : Disjoint a n (enterStack s) 32)
    (v : Fin 4 → BitVec 64) :
    Memory.Agree ((((m.write64 (enterStack s) (v 0)).write64
      (enterStack s + 8#64) (v 1)).write64
      (enterStack s + 16#64) (v 2)).write64
      (enterStack s + 16#64 + 8#64) (v 3)) m a n := by
  have slot (i : Fin 4) : Disjoint a n (enterStack s + BitVec.ofNat 64 (8 * i.val)) 8 :=
    fun p region member => separate p region (Memory.stack_subspan i member)
  have eq : Memory.Agree m m a n := fun _ _ => rfl
  have s0 : Disjoint a n (enterStack s) 8 := by simpa using slot 0
  have s1 : Disjoint a n (enterStack s + 8#64) 8 := slot 1
  have s2 : Disjoint a n (enterStack s + 16#64) 8 := slot 2
  have s3 : Disjoint a n (enterStack s + 16#64 + 8#64) 8 := by
    simpa [BitVec.add_assoc] using slot 3
  exact (((eq.write64 s0).write64 s1).write64 s2).write64 s3

omit placement in
theorem prologue_write_permissions (s : State) (stack : StackBoundary s) (i : Fin 4)
    (notFp : i ≠ 0) (notLr : i ≠ 1) :
    ((s.mem.write64 (enterStack s) (s.readReg64 .x29)).write64
      (enterStack s + 8#64) (s.readReg64 .lr)).canWrite
        (enterStack s + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  have fp := Memory.stack_slot_disjoint (enterStack s) i 0 notFp
  have lr := Memory.stack_slot_disjoint (enterStack s) i 1 notLr
  have reflexive : Memory.Agree s.mem s.mem (enterStack s + BitVec.ofNat 64 (8 * i.val)) 8 :=
    fun _ _ => rfl
  have first := reflexive.write64 (value := s.readReg64 .x29) fp
  have second := first.write64 (value := s.readReg64 .lr) lr
  have same := second.canWrite
  simp only [Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.mul_one,
    BitVec.add_zero] at same
  exact same.trans (stack.writeSlot i)

set_option maxRecDepth 4096 in
theorem prologue_stack (base : BitVec 64) (s : State) (stack : StackBoundary s) :
    let p := prologue base s
    p.sp = enterStack s ∧ p.pc = s.pc + 12#64 ∧
      p.status = s.status ∧ p.readReg64 .x0 = s.readReg64 .x0 ∧ p.readReg64 .x1 = s.readReg64 .x1 ∧
      p.mem = ((((s.mem.write64 (enterStack s) (s.readReg64 .x29)).write64
        (enterStack s + 8#64) (s.readReg64 .lr)).write64
        (enterStack s + 16#64) (s.readReg64 .x0)).write64
        (enterStack s + 16#64 + 8#64) (s.readReg64 .x1)) := by
  have w0 : s.mem.canWrite (enterStack s) 8 = true := by simpa using stack.writeSlot 0
  have w1 : s.mem.canWrite (enterStack s + 8#64) 8 = true := by simpa using stack.writeSlot 1
  let saved := (s.mem.write64 (enterStack s) (s.readReg64 .x29)).write64
    (enterStack s + 8#64) (s.readReg64 .lr)
  have w2 : saved.canWrite (enterStack s + 16#64) 8 = true := by
    simpa using prologue_write_permissions s stack 2 (by decide) (by decide)
  have w3 : saved.canWrite (enterStack s + 16#64 + 8#64) 8 = true := by
    simpa [BitVec.add_assoc] using prologue_write_permissions s stack 3 (by decide) (by decide)
  rw [prefix_effect base s stack.aligned w0 w1 w2 w3]
  simp [State.setPC, State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
    BitVec.add_assoc]

namespace Writer
open Libp2p.VarintPut.ARM64

/-- The whole-buffer borrowing contract entails each writer's two subloans. -/
structure Loan (m : Arm64.Memory) (input output : BitVec 64) : Prop where
  readable : m.canRead input 8 = true
  writeFirst : m.canWrite (output + 8#64) 8 = true
  writeSecond : m.canWrite (output + 8#64 + 8#64) 8 = true
  byteWritable : ∀ i, i ≤ 9 → m.canWrite (output + 8#64 + BitVec.ofNat 64 i) 1 = true
  lengthWritable : m.canWrite output 8 = true
  inputAligned : input.toNat % 8 = 0
  outputAligned : output.toNat % 8 = 0
  inputExtent : input.toNat + 8 ≤ 2^64
  outputExtent : output.toNat + 24 ≤ 2^64
  separate : Disjoint input 8 output 24

omit placement in
theorem Loan.agree {m n : Arm64.Memory} {input output : BitVec 64} (loan : Loan m input output)
    (inputAgree : Memory.Agree n m input 8) (outputAgree : Memory.Agree n m output 24) :
    Loan n input output := by
  refine ⟨inputAgree.canRead.trans loan.readable, ?_, ?_, ?_, ?_, loan.inputAligned,
    loan.outputAligned, loan.inputExtent, loan.outputExtent, loan.separate⟩
  · exact (Memory.Agree.canWrite (fun a h => outputAgree a (subspan (offset := 8) (by decide) h))).trans loan.writeFirst
  · have h : Memory.Agree n m (output + 8#64 + 8#64) 8 := by
      rw [BitVec.add_assoc]
      exact fun a h => outputAgree a (subspan (offset := 16) (by decide) h)
    exact h.canWrite.trans loan.writeSecond
  · intro i hi
    have h : Memory.Agree n m (output + 8#64 + BitVec.ofNat 64 i) 1 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact fun a h => outputAgree a (subspan (offset := 8 + i) (by omega) h)
    exact h.canWrite.trans (loan.byteWritable i hi)
  · have h : Memory.Agree n m output 8 :=
      fun a ⟨i, hi, eq⟩ => outputAgree a ⟨i, by omega, eq⟩
    exact h.canWrite.trans loan.lengthWritable

omit placement in
theorem Loan.entry {s : State} {base : BitVec 64}
    (loan : Loan s.mem (s.readReg64 .x0) (s.readReg64 .x1))
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base)
    (spAligned : s.sp.toNat % 16 = 0) (retAligned : (s.readReg64 .lr).toNat % 4 = 0)
    (retOutside : ¬Span base 60 (s.readReg64 .lr)) (codeExtent : base.toNat + 60 ≤ 2^64)
    (codeSeparate : Disjoint (s.readReg64 .x1) 24 base 60) : Entry base s := by
  refine ⟨loaded, running, pc, loan.readable, loan.writeFirst, loan.writeSecond,
    loan.byteWritable, ?_, loan.inputAligned, loan.outputAligned, spAligned, retAligned, retOutside,
    loan.inputExtent, loan.outputExtent, codeExtent, loan.separate, ?_⟩
  · simpa only [BitVec.add_zero] using loan.lengthWritable
  · intro i hi j hj eq
    exact codeSeparate _ ⟨i, hi, rfl⟩ ⟨j, hj, eq⟩

omit placement in
/-- All projections refer to the same retirement run. -/
theorem call (base : BitVec 64) (s : State) (entry : Entry base s) :
    ∃ final, Run base s final ∧ final.pc = s.readReg64 .lr ∧
      final.sp = s.sp ∧ final.status = s.status ∧ final.vregs = s.vregs ∧
      (∀ r, Reg.x0 ≠ r → Reg.x2 ≠ r → Reg.x3 ≠ r → final.readReg64 r = s.readReg64 r) ∧
      final.readReg64 .x0 = 0 ∧ Output s final.mem ∧
      TraceFootprint base (fun a => InBuffer (s.readReg64 .x0) 8 a ∨ InBuffer (s.readReg64 .x1) 24 a)
        (trace base s) ∧
      (∀ a, ¬ InBuffer (s.readReg64 .x1) 24 a → final.mem.cells a = s.mem.cells a) ∧
      (trace base s).length ≤ 65 ∧ ambient final = ambient s := by
  obtain ⟨abi, run, sp, pc, status, vectors, regs⟩ := equal.abi base s entry
  obtain ⟨out, outRun, zero, result⟩ := equal.reference base s entry
  obtain ⟨mem, memRun, traceSafe, _, frame⟩ := equal.memorySafety base s entry
  obtain ⟨_, _, bound, _, _, _, _⟩ := equal.termination base s entry
  obtain ⟨eff, effRun, effects⟩ := equal.effects base s entry
  have same (t : State) (h : Run base s t) : t = abi := h.toRuns.deterministic run.toRuns
  have outEq := same out outRun
  have memEq := same mem memRun
  have effEq := same eff effRun
  subst out
  subst mem
  subst eff
  exact ⟨abi, run, pc, sp, status, vectors, regs, zero, result, traceSafe, frame, bound, effects⟩

end Writer
structure Entry (base : BitVec 64) (s : State) : Prop where
  wrapperImage : loaded base s.mem
  writerImage : VarintPut.ARM64.HasImage (writer base) s.mem
  pc : s.pc = base
  running : s.status = .Running
  stack : StackBoundary s
  stackWrapper : Disjoint base 40 (enterStack s) 32
  stackWriter : Disjoint (writer base) 60 (enterStack s) 32
  writerExtent : (writer base).toNat + 60 ≤ 2^64
  codeSeparate : Disjoint base 40 (writer base) 60
  inputStack : Disjoint (s.readReg64 .x0) 16 (enterStack s) 32
  outputStack : Disjoint (s.readReg64 .x1) 48 (enterStack s) 32
  inputOutput : Disjoint (s.readReg64 .x0) 16 (s.readReg64 .x1) 48
  outputWrapper : Disjoint (s.readReg64 .x1) 48 base 40
  outputWriter : Disjoint (s.readReg64 .x1) 48 (writer base) 60
  first : Writer.Loan s.mem (s.readReg64 .x0) (s.readReg64 .x1)
  second : Writer.Loan s.mem (s.readReg64 .x0 + 8#64) (s.readReg64 .x1 + 24#64)
  returnOutside : ¬Span base 40 (s.readReg64 .lr) ∧ ¬Span (writer base) 60 (s.readReg64 .lr)

def firstCall (base : BitVec 64) (s : State) : State :=
  (program base).evalInst instructions[3]! (prologue base s)

theorem prologue_frame (base : BitVec 64) (s : State) (stack : StackBoundary s)
    {address : BitVec 64} {size : Nat}
    (separate : Disjoint address size (enterStack s) 32) :
    Memory.Agree (prologue base s).mem s.mem address size := by
  have saved := (prologue_stack base s stack).2.2.2.2.2
  rw [saved]
  exact stack_writes_frame separate (fun i => s.readReg64 ([Reg.x29, Reg.lr, Reg.x0, Reg.x1][i.val]'i.isLt))

theorem first_call_entry (base : BitVec 64) (s : State) (entry : Entry base s) :
    VarintPut.ARM64.Entry (writer base) (firstCall base s) := by
  let p := prologue base s
  let c := firstCall base s
  obtain ⟨sp, pc, status, input, out, _⟩ := prologue_stack base s entry.stack
  have branchPC : p.pc = atSite base 3 := by
    rw [pc, entry.pc]
    rfl
  have effect : c = (p.writeReg64 .lr (atSite base 4)).setPC (writer base) :=
    (branch_writer base p).1 branchPC
  have inReg : c.readReg64 .x0 = s.readReg64 .x0 := by
    rw [effect]
    simpa [State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write] using input
  have outReg : c.readReg64 .x1 = s.readReg64 .x1 := by
    rw [effect]
    simpa [State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write] using out
  have link : c.readReg64 .lr = atSite base 4 := by
    simp [effect, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
  have mem : c.mem = p.mem := by simp [effect, State.writeReg64, State.setPC]
  have inSource : Memory.Agree c.mem s.mem (s.readReg64 .x0) 8 := by
    rw [mem]
    exact prologue_frame base s entry.stack fun a ⟨i, hi, addr⟩ =>
      entry.inputStack a ⟨i, by omega, addr⟩
  have outSource : Memory.Agree c.mem s.mem (s.readReg64 .x1) 24 := by
    rw [mem]
    exact prologue_frame base s entry.stack fun a ⟨i, hi, addr⟩ =>
      entry.outputStack a ⟨i, by omega, addr⟩
  have loan : Writer.Loan c.mem (c.readReg64 .x0) (c.readReg64 .x1) := by
    rw [inReg, outReg]
    exact entry.first.agree inSource outSource
  refine loan.entry ?_ ?_ ?_ ?_ ?_ ?_ entry.writerExtent ?_
  · rw [mem]
    exact (prologue_frame base s entry.stack entry.stackWriter).writerImage entry.writerImage
  · simpa [effect, State.writeReg64, State.setPC, show p.status = s.status from status] using entry.running
  · simp [effect, State.setPC]
  · have unchanged : c.sp = p.sp := by simp [effect, State.writeReg64, State.setPC]
    rw [unchanged, sp]
    exact enterStack_aligned s entry.stack.aligned
  · rw [link]
    exact (entry.wrapperImage 4).1
  · rw [link]
    intro inside
    exact entry.codeSeparate _ ⟨16, by decide, rfl⟩ inside
  · rw [outReg]
    intro a ⟨i, hi, addr⟩
    exact entry.outputWriter a ⟨i, by omega, addr⟩

theorem first_call_regs (base : BitVec 64) (s : State) (entry : Entry base s) :
    let c := firstCall base s
    c.sp = enterStack s ∧ c.readReg64 .lr = atSite base 4 ∧ c.status = s.status ∧
      c.readReg64 .x0 = s.readReg64 .x0 ∧ c.readReg64 .x1 = s.readReg64 .x1 ∧
      c.mem = (prologue base s).mem := by
  let p := prologue base s
  obtain ⟨sp, pc, status, input, out, _⟩ := prologue_stack base s entry.stack
  have branchPC : p.pc = atSite base 3 := by
    rw [pc, entry.pc]
    rfl
  unfold firstCall
  rw [(branch_writer base p).1 branchPC]
  simp [State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  exact ⟨sp, status, input, out, rfl⟩

omit placement in
theorem stack_word_read {m : Arm64.Memory} {stack : BitVec 64} (i j : Fin 4)
    (v : BitVec 64) (distinct : i ≠ j) :
    (m.write64 (stack + BitVec.ofNat 64 (8 * j.val)) v).read64
      (stack + BitVec.ofNat 64 (8 * i.val)) =
      m.read64 (stack + BitVec.ofNat 64 (8 * i.val)) := by
  have noAlias := Memory.stack_slot_disjoint stack i j distinct
  have same : Memory.Agree m m (stack + BitVec.ofNat 64 (8 * i.val)) 8 := fun _ _ => rfl
  exact (same.write64 (value := v) noAlias).read64

theorem prologue_args_saved (base : BitVec 64) (s : State) (boundary : StackBoundary s) :
    (prologue base s).mem.read64 (enterStack s + 16#64) = s.readReg64 .x0 ∧
      (prologue base s).mem.read64 (enterStack s + 16#64 + 8#64) = s.readReg64 .x1 := by
  rw [(prologue_stack base s boundary).2.2.2.2.2]
  constructor
  · let m := (((s.mem.write64 (enterStack s) (s.readReg64 .x29)).write64
      (enterStack s + 8#64) (s.readReg64 .lr)).write64
      (enterStack s + 16#64) (s.readReg64 .x0))
    have stable : (m.write64 (enterStack s + 16#64 + 8#64) (s.readReg64 .x1)).read64
        (enterStack s + 16#64) = m.read64 (enterStack s + 16#64) := by
      simpa [BitVec.add_assoc] using
        stack_word_read (stack := enterStack s) (m := m) 2 3 (s.readReg64 .x1) (by decide)
    exact stable.trans (VarintLength.ARM64.read64_after_write64 _ _ _)
  · exact VarintLength.ARM64.read64_after_write64 _ _ _

def secondCall (base : BitVec 64) (f : State) : State :=
  [4, 5, 6, 7].foldl (fun state index => (program base).evalInst instructions[index]! state) f

theorem second_call_effect (base : BitVec 64) (f : State)
    (sp : f.spAligned = true) (pc : f.pc = atSite base 4)
    (r0 : f.mem.canRead (f.sp + 16#64) 8 = true)
    (r1 : f.mem.canRead (f.sp + 16#64 + 8#64) 8 = true) :
    secondCall base f =
      (((f.writeReg64 .x0 (f.mem.read64 (f.sp + 16#64) + 8#64)).writeReg64
        .x1 (f.mem.read64 (f.sp + 16#64 + 8#64) + 24#64)).writeReg64
        .lr (atSite base 8)).setPC (writer base) := by
  unfold secondCall
  simp only [List.foldl_cons, List.foldl_nil]
  rw [restore_arguments base f sp r0 r1, (offset_arguments base _).1, (offset_arguments base _).2]
  rw [(branch_writer base _).2]
  · simp [State.setPC, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
    funext i
    by_cases a : i = 30#5 <;> by_cases b : i = 1#5 <;> by_cases c : i = 0#5 <;> simp [a, b, c]
  · simp [State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      pc, atSite, BitVec.add_assoc]
    rfl

theorem prologue_read_grant (base : BitVec 64) (s : State) (stack : StackBoundary s) (j : Fin 4) :
    (prologue base s).mem.canRead (enterStack s + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
  rw [(prologue_stack base s stack).2.2.2.2.2]
  repeat apply Memory.write64_canRead
  exact stack.readSlot j

theorem first_result_agree {base : BitVec 64} {s f : State} (entry : Entry base s)
    (frame : ∀ a, ¬Span ((firstCall base s).readReg64 .x1) 24 a →
      f.mem.cells a = (firstCall base s).mem.cells a)
    {address : BitVec 64} {size : Nat} (separate : Disjoint address size (s.readReg64 .x1) 24) :
    Memory.Agree f.mem (prologue base s).mem address size := by
  obtain ⟨_, _, _, _, out, mem⟩ := first_call_regs base s entry
  intro a region
  rw [← mem]
  exact frame a (fun member => separate a region (out ▸ member))

theorem second_call_facts (base : BitVec 64) (s f : State) (entry : Entry base s)
    (ret : f.pc = (firstCall base s).readReg64 .lr)
    (sp : f.sp = (firstCall base s).sp)
    (status : f.status = (firstCall base s).status)
    (frame : ∀ a, ¬Span ((firstCall base s).readReg64 .x1) 24 a →
      f.mem.cells a = (firstCall base s).mem.cells a) :
    let c := secondCall base f
    c.sp = enterStack s ∧ c.readReg64 .lr = atSite base 8 ∧ c.mem = f.mem ∧
      c.readReg64 .x0 = s.readReg64 .x0 + 8#64 ∧ c.readReg64 .x1 = s.readReg64 .x1 + 24#64 ∧
      VarintPut.ARM64.Entry (writer base) c := by
  let p := prologue base s
  let c := secondCall base f
  obtain ⟨firstSp, firstRet, firstStatus, firstIn, firstOut, _⟩ := first_call_regs base s entry
  have stack : f.sp = enterStack s := sp.trans firstSp
  have stackAgree : Memory.Agree f.mem p.mem (enterStack s) 32 :=
    first_result_agree entry frame fun a stk ⟨i, hi, eq⟩ => entry.outputStack a ⟨i, by omega, eq⟩ stk
  have inSlot : Memory.Agree f.mem p.mem (f.sp + 16#64) 8 := by
    rw [stack]
    exact stackAgree.subspan (offset := 16) (by decide)
  have outSlot : Memory.Agree f.mem p.mem (f.sp + 16#64 + 8#64) 8 := by
    rw [stack, BitVec.add_assoc]
    exact stackAgree.subspan (offset := 24) (by decide)
  have readIn : p.mem.canRead (f.sp + 16#64) 8 = true := by
    rw [stack]
    exact prologue_read_grant base s entry.stack 2
  have readOut : p.mem.canRead (f.sp + 16#64 + 8#64) 8 = true := by
    rw [stack, BitVec.add_assoc]
    exact prologue_read_grant base s entry.stack 3
  obtain ⟨savedIn, savedOut⟩ := prologue_args_saved base s entry.stack
  have input : f.mem.read64 (f.sp + 16#64) = s.readReg64 .x0 := by
    rw [inSlot.read64, stack]
    exact savedIn
  have output : f.mem.read64 (f.sp + 16#64 + 8#64) = s.readReg64 .x1 := by
    rw [outSlot.read64, stack]
    exact savedOut
  have aligned : f.sp.toNat % 16 = 0 := by
    rw [stack]
    exact enterStack_aligned s entry.stack.aligned
  have effect : c = (((f.writeReg64 .x0 (s.readReg64 .x0 + 8#64)).writeReg64
        .x1 (s.readReg64 .x1 + 24#64)).writeReg64 .lr (atSite base 8)).setPC (writer base) := by
    rw [show c = secondCall base f from rfl, second_call_effect base f ((sp_alignment f).mpr aligned)
      (ret.trans firstRet) (inSlot.canRead.trans readIn) (outSlot.canRead.trans readOut), input, output]
  have inputReg : c.readReg64 .x0 = s.readReg64 .x0 + 8#64 := by
    simp [effect, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have outputReg : c.readReg64 .x1 = s.readReg64 .x1 + 24#64 := by
    simp [effect, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have link : c.readReg64 .lr = atSite base 8 := by
    simp [effect, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have mem : c.mem = f.mem := by simp [effect, State.setPC, State.writeReg64]
  have inAgree : Memory.Agree f.mem s.mem (s.readReg64 .x0 + 8#64) 8 := by
    have first := first_result_agree entry frame (address := s.readReg64 .x0 + 8#64) (size := 8)
      fun a addr ⟨i, hi, eq⟩ => entry.inputOutput a (subspan (offset := 8) (by decide) addr)
        ⟨i, by omega, eq⟩
    exact first.trans ((prologue_frame base s entry.stack entry.inputStack).subspan (offset := 8) (by decide))
  have outAgree : Memory.Agree f.mem s.mem (s.readReg64 .x1 + 24#64) 24 := by
    have first := first_result_agree entry frame (address := s.readReg64 .x1 + 24#64) (size := 24)
      fun a right left => results_disjoint _ a left right
    exact first.trans ((prologue_frame base s entry.stack entry.outputStack).subspan (offset := 24) (by decide))
  have loan : Writer.Loan c.mem (c.readReg64 .x0) (c.readReg64 .x1) := by
    rw [mem, inputReg, outputReg]
    exact entry.second.agree inAgree outAgree
  have stackEq : c.sp = enterStack s := by
    simpa [effect, State.setPC, State.writeReg64] using stack
  refine ⟨stackEq, link, mem, inputReg, outputReg, loan.entry ?_ ?_ ?_ ?_ ?_ ?_ entry.writerExtent ?_⟩
  · rw [mem]
    have frameAfter := first_result_agree entry frame (address := writer base) (size := 60)
      fun a code ⟨i, hi, addr⟩ => entry.outputWriter a ⟨i, by omega, addr⟩ code
    exact (frameAfter.trans (prologue_frame base s entry.stack entry.stackWriter)).writerImage entry.writerImage
  · simpa [effect, State.setPC, State.writeReg64, status, firstStatus] using entry.running
  · simp [effect, State.setPC]
  · simpa [effect, State.setPC, State.writeReg64] using aligned
  · rw [link]
    exact (entry.wrapperImage 8).1
  · rw [link]
    intro inside
    exact entry.codeSeparate _ ⟨32, by decide, rfl⟩ inside
  · rw [outputReg]
    intro a part image
    exact entry.outputWriter a (subspan (offset := 24) (by decide) part) image

theorem prologue_return_saved (base : BitVec 64) (s : State) (boundary : StackBoundary s) :
    (prologue base s).mem.read64 (enterStack s) = s.readReg64 .x29 ∧
      (prologue base s).mem.read64 (enterStack s + 8#64) = s.readReg64 .lr := by
  let fp := s.mem.write64 (enterStack s) (s.readReg64 .x29)
  let lr := fp.write64 (enterStack s + 8#64) (s.readReg64 .lr)
  let input := lr.write64 (enterStack s + 16#64) (s.readReg64 .x0)
  let out := input.write64 (enterStack s + 16#64 + 8#64) (s.readReg64 .x1)
  have last : (prologue base s).mem = out := (prologue_stack base s boundary).2.2.2.2.2
  rw [last]
  constructor
  · have e3 : out.read64 (enterStack s) = input.read64 (enterStack s) := by
      simpa [out, BitVec.add_assoc] using
        stack_word_read (stack := enterStack s) (m := input) 0 3 (s.readReg64 .x1) (by decide)
    have e2 : input.read64 (enterStack s) = lr.read64 (enterStack s) := by
      simpa [input] using
        stack_word_read (stack := enterStack s) (m := lr) 0 2 (s.readReg64 .x0) (by decide)
    have e1 : lr.read64 (enterStack s) = fp.read64 (enterStack s) := by
      simpa [lr] using
        stack_word_read (stack := enterStack s) (m := fp) 0 1 (s.readReg64 .lr) (by decide)
    rw [e3, e2, e1]
    exact VarintLength.ARM64.read64_after_write64 _ _ _
  · have e3 : out.read64 (enterStack s + 8#64) = input.read64 (enterStack s + 8#64) := by
      simpa [out, BitVec.add_assoc] using
        stack_word_read (stack := enterStack s) (m := input) 1 3 (s.readReg64 .x1) (by decide)
    have e2 : input.read64 (enterStack s + 8#64) = lr.read64 (enterStack s + 8#64) := by
      simpa [input] using
        stack_word_read (stack := enterStack s) (m := lr) 1 2 (s.readReg64 .x0) (by decide)
    rw [e3, e2]
    exact VarintLength.ARM64.read64_after_write64 _ _ _

def epilogue (base : BitVec 64) (f : State) : State :=
  (program base).evalInst instructions[9]! ((program base).evalInst instructions[8]! f)

theorem epilogue_effect (base : BitVec 64) (s f : State) (stack : StackBoundary s)
    (sp : f.sp = enterStack s) (saved : Memory.Agree f.mem (prologue base s).mem (enterStack s) 32) :
    epilogue base f = (((f.writeReg64 .sp s.sp).writeReg64 .x29 (s.readReg64 .x29)).writeReg64
      .lr (s.readReg64 .lr)).setPC (s.readReg64 .lr) := by
  let p := prologue base s
  have slot0 : Memory.Agree f.mem p.mem f.sp 8 := by
    rw [sp]
    exact fun a ⟨i, hi, addr⟩ => saved a ⟨i, by omega, addr⟩
  have slot1 : Memory.Agree f.mem p.mem (f.sp + 8#64) 8 := by
    rw [sp]
    exact saved.subspan (offset := 8) (by decide)
  have read0 : p.mem.canRead f.sp 8 = true := by
    rw [sp]
    simpa using prologue_read_grant base s stack 0
  have read1 : p.mem.canRead (f.sp + 8#64) 8 = true := by
    rw [sp]
    exact prologue_read_grant base s stack 1
  have aligned : f.spAligned = true := (sp_alignment f).mpr (sp ▸ enterStack_aligned s stack.aligned)
  obtain ⟨fp, lr⟩ := prologue_return_saved base s stack
  have fp' : f.mem.read64 f.sp = s.readReg64 .x29 := by
    rw [slot0.read64, sp]
    exact fp
  have lr' : f.mem.read64 (f.sp + 8#64) = s.readReg64 .lr := by
    rw [slot1.read64, sp]
    exact lr
  have reset : f.sp + 32#64 = s.sp := by
    rw [sp, enterStack, BitVec.add_assoc, show 18446744073709551584#64 + 32#64 = 0#64 by decide, BitVec.add_zero]
  unfold epilogue
  rw [restore_return base f aligned (slot0.canRead.trans read0) (slot1.canRead.trans read1),
    return_to_caller, fp', lr', reset]
  simp [State.setPC, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]

theorem first_call_fetch (base : BitVec 64) (s : State) (entry : Entry base s) :
    fetchedStep base 3 (prologue base s) (firstCall base s) := by
  have grant2 := prologue_frame base s entry.stack entry.stackWrapper
  obtain ⟨_, pc2, run2, _⟩ := prologue_stack base s entry.stack
  exact fetched base 3 (prologue base s) (grant2.loaded entry.wrapperImage)
    (by rw [pc2, entry.pc]; rfl) (run2.trans entry.running)

open VarintPut.ARM64 (Access)

def observe (s : State) (i : Instr) : Access :=
  match i with
  | .ldp .W64 _ _ _ mode => (s.pc, some ((evalAddrMode s mode).1, 16))
  | _ => VarintPut.ARM64.observe s i

def allowed (s : State) (inst : Instr) : Prop :=
  match inst with
  | .stp .W64 _ _ mode =>
    s.spAligned = true ∧ s.mem.canWrite (evalAddrMode s mode).1 8 = true ∧
      s.mem.canWrite ((evalAddrMode s mode).1 + 8#64) 8 = true
  | .ldp .W64 _ _ _ mode =>
    s.spAligned = true ∧ s.mem.canRead (evalAddrMode s mode).1 8 = true ∧
      s.mem.canRead ((evalAddrMode s mode).1 + 8#64) 8 = true
  | _ => True

def GrantedStep (base : BitVec 64) (i : Fin 10) (s t : State) : Prop :=
  fetchedStep base i s t ∧ allowed s instructions[i.val]!

theorem fetched_effect (base : BitVec 64) (site : Fin 10) (s t : State)
    (image : loaded base s.mem) (pc : s.pc = atSite base site) (running : s.status = .Running)
    (effect : (program base).evalInst instructions[site.val]! s = t) :
    fetchedStep base site s t :=
  ⟨pc, running, (fetched base site s image pc running).2.2.1, effect.symm⟩

private theorem prologue_tail (base : BitVec 64) (s a b : State)
    (h0 : (program base).evalInst instructions[0]! s = a)
    (h1 : (program base).evalInst instructions[1]! a = b) :
    (program base).evalInst instructions[2]! b = prologue base s := by
  unfold prologue
  rw [h0, h1]

omit placement in
private theorem save_projections (s : State) (saved : Arm64.Memory) (stack : BitVec 64) :
    let a := ((s.setMem saved).writeReg64 .sp stack).advancePC
    a.pc = s.pc + 4#64 ∧ a.mem = saved ∧ a.status = s.status := by
  simp [State.advancePC, State.writeReg64, State.setMem]

omit placement in
private theorem frame_projections (s : State) :
    let b := (s.writeReg64 .x29 s.sp).advancePC
    b.pc = s.pc + 4#64 ∧ b.mem = s.mem ∧ b.status = s.status := by
  simp [State.advancePC, State.writeReg64]

set_option maxRecDepth 4096 in
theorem prologue_fetched (base : BitVec 64) (s : State) (entry : Entry base s) :
    ∃ a b, GrantedStep base 0 s a ∧ GrantedStep base 1 a b ∧
      GrantedStep base 2 b (prologue base s) ∧
      GrantedStep base 3 (prologue base s) (firstCall base s) := by
  let saved := (s.mem.write64 (enterStack s) (s.readReg64 .x29)).write64
    (enterStack s + 8#64) (s.readReg64 .lr)
  have w0 : s.mem.canWrite (enterStack s) 8 = true := by simpa using entry.stack.writeSlot 0
  have w1 : s.mem.canWrite (enterStack s + 8#64) 8 = true := by simpa using entry.stack.writeSlot 1
  let a := ((s.setMem saved).writeReg64 .sp (enterStack s)).advancePC
  let b := (a.writeReg64 .x29 a.sp).advancePC
  have ea : (program base).evalInst instructions[0]! s = a :=
    spill_return base s ((sp_alignment s).mpr entry.stack.aligned) w0 w1
  have eb : (program base).evalInst instructions[1]! a = b := set_frame_pointer base a
  have pa : a.pc = atSite base 1 := by
    rw [(save_projections s saved (enterStack s)).1, entry.pc]
    rfl
  have pb : b.pc = atSite base 2 := by
    rw [(frame_projections a).1, pa, atSite, BitVec.add_assoc]
    rfl
  have ra : a.status = .Running := (save_projections s saved (enterStack s)).2.2.trans entry.running
  have rb : b.status = .Running := (frame_projections a).2.2.trans ra
  have reflexive : Memory.Agree s.mem s.mem base 40 := fun _ _ => rfl
  have slot0 : Disjoint base 40 (enterStack s) 8 := by
    simpa using (fun a code slot => entry.stackWrapper a code (Memory.stack_subspan 0 slot) :
      Disjoint base 40 (enterStack s + 0#64) 8)
  have slot1 : Disjoint base 40 (enterStack s + 8#64) 8 :=
    fun a code slot => entry.stackWrapper a code (Memory.stack_subspan 1 slot)
  have preserved : Memory.Agree saved s.mem base 40 :=
    (reflexive.write64 slot0).write64 slot1
  have imageA : loaded base a.mem := by
    rw [(save_projections s saved (enterStack s)).2.1]
    exact preserved.loaded entry.wrapperImage
  have imageB : loaded base b.mem := by
    rw [(frame_projections a).2.1]
    exact imageA
  have combined := prologue_tail base s a b ea eb
  have w0' : allowed s instructions[0]! := ⟨(sp_alignment s).mpr entry.stack.aligned, w0, w1⟩
  have updatedSP (t : State) (m : Arm64.Memory) (x : BitVec 64) :
      ((t.setMem m).writeReg64 .sp x).advancePC.sp = x := rfl
  have frameSP (t : State) : (t.writeReg64 .x29 t.sp).advancePC.sp = t.sp := rfl
  have atSP : b.sp = enterStack s := (frameSP a).trans (updatedSP s saved (enterStack s))
  have atMem : b.mem = saved := (frame_projections a).2.1.trans (save_projections s saved (enterStack s)).2.1
  have w2' : allowed b instructions[2]! := by
    change b.spAligned = true ∧ b.mem.canWrite (b.sp + 16#64) 8 = true ∧
      b.mem.canWrite (b.sp + 16#64 + 8#64) 8 = true
    have alignment : b.spAligned = true := (sp_alignment b).mpr (atSP ▸ enterStack_aligned s entry.stack.aligned)
    rw [atSP, atMem]
    exact ⟨alignment, prologue_write_permissions s entry.stack 2 (by decide) (by decide),
      by simpa only [BitVec.add_assoc] using prologue_write_permissions s entry.stack 3 (by decide) (by decide)⟩
  exact ⟨a, b,
    ⟨fetched_effect base 0 s a entry.wrapperImage (by rw [entry.pc]; simp [atSite]) entry.running ea, w0'⟩,
    ⟨fetched_effect base 1 a b imageA pa ra eb, trivial⟩,
    ⟨fetched_effect base 2 b _ imageB pb rb combined, w2'⟩,
    ⟨first_call_fetch base s entry, trivial⟩⟩

omit placement in
private theorem offsets_projections (s : State) (x y : BitVec 64) :
    (let a := (s.writeReg64 .x0 x).advancePC
     a.pc = s.pc + 4#64 ∧ a.mem = s.mem ∧ a.status = s.status) ∧
    (let b := (s.writeReg64 .x1 y).advancePC
     b.pc = s.pc + 4#64 ∧ b.mem = s.mem ∧ b.status = s.status) ∧
    (let c := ((s.writeReg64 .x0 x).writeReg64 .x1 y).advancePC
     c.pc = s.pc + 4#64 ∧ c.mem = s.mem ∧ c.status = s.status) := by
  simp [State.advancePC, State.writeReg64]

omit placement in
private theorem next_site (base : BitVec 64) (i : Fin 9) :
    atSite base ⟨i.val, by omega⟩ + 4#64 = atSite base ⟨i.val + 1, by omega⟩ := by
  unfold atSite
  rw [BitVec.add_assoc]
  congr 1
  rw [← BitVec.ofNat_add]
  congr 1

private theorem middle_tail (base : BitVec 64) (s a b c : State)
    (h4 : (program base).evalInst instructions[4]! s = a)
    (h5 : (program base).evalInst instructions[5]! a = b)
    (h6 : (program base).evalInst instructions[6]! b = c) :
    (program base).evalInst instructions[7]! c = secondCall base s := by
  unfold secondCall
  simp only [List.foldl_cons, List.foldl_nil]
  rw [h4, h5, h6]

theorem middle_fetched (base : BitVec 64) (s : State) (image : loaded base s.mem)
    (pc : s.pc = atSite base 4) (running : s.status = .Running) (aligned : s.spAligned = true)
    (r0 : s.mem.canRead (s.sp + 16#64) 8 = true)
    (r1 : s.mem.canRead (s.sp + 16#64 + 8#64) 8 = true) :
    ∃ a b c, GrantedStep base 4 s a ∧ GrantedStep base 5 a b ∧
      GrantedStep base 6 b c ∧ GrantedStep base 7 c (secondCall base s) := by
  let x := s.mem.read64 (s.sp + 16#64)
  let y := s.mem.read64 (s.sp + 16#64 + 8#64)
  let a := ((s.writeReg64 .x0 x).writeReg64 .x1 y).advancePC
  let b := (a.writeReg64 .x0 (a.readReg64 .x0 + 8#64)).advancePC
  let c := (b.writeReg64 .x1 (b.readReg64 .x1 + 24#64)).advancePC
  have ea : (program base).evalInst instructions[4]! s = a := restore_arguments base s aligned r0 r1
  have eb : (program base).evalInst instructions[5]! a = b := (offset_arguments base a).1
  have ec : (program base).evalInst instructions[6]! b = c := (offset_arguments base b).2
  have fa := (offsets_projections s x y).2.2
  have fb := (offsets_projections a (a.readReg64 .x0 + 8#64) 0).1
  have fc := (offsets_projections b 0 (b.readReg64 .x1 + 24#64)).2.1
  have pa : a.pc = atSite base 5 := by
    rw [fa.1, pc]
    exact next_site base 4
  have pb : b.pc = atSite base 6 := by
    rw [fb.1, pa]
    exact next_site base 5
  have pc' : c.pc = atSite base 7 := by
    rw [fc.1, pb]
    exact next_site base 6
  have imageA : loaded base a.mem := by rw [fa.2.1]; exact image
  have imageB : loaded base b.mem := by rw [fb.2.1]; exact imageA
  have imageC : loaded base c.mem := by rw [fc.2.1]; exact imageB
  have ra : a.status = .Running := fa.2.2.trans running
  have rb : b.status = .Running := fb.2.2.trans ra
  have rc : c.status = .Running := fc.2.2.trans rb
  exact ⟨a, b, c, ⟨fetched_effect base 4 s a image pc running ea, ⟨aligned, r0, r1⟩⟩,
    ⟨fetched_effect base 5 a b imageA pa ra eb, trivial⟩, ⟨fetched_effect base 6 b c imageB pb rb ec, trivial⟩,
    ⟨fetched_effect base 7 c _ imageC pc' rc (middle_tail base s a b c ea eb ec), trivial⟩⟩

omit placement in
private theorem restore_projections (s : State) (stack fp lr : BitVec 64) :
    let a := (((s.writeReg64 .sp stack).writeReg64 .x29 fp).writeReg64 .lr lr).advancePC
    a.pc = s.pc + 4#64 ∧ a.mem = s.mem ∧ a.status = s.status := by
  simp [State.advancePC, State.writeReg64]

private theorem finish_tail (base : BitVec 64) (s a : State)
    (h8 : (program base).evalInst instructions[8]! s = a) :
    (program base).evalInst instructions[9]! a = epilogue base s := by
  unfold epilogue
  rw [h8]

theorem epilogue_fetched (base : BitVec 64) (s : State) (image : loaded base s.mem)
    (pc : s.pc = atSite base 8) (running : s.status = .Running) (aligned : s.spAligned = true)
    (r0 : s.mem.canRead s.sp 8 = true) (r1 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    ∃ a, GrantedStep base 8 s a ∧ GrantedStep base 9 a (epilogue base s) := by
  let fp := s.mem.read64 s.sp
  let lr := s.mem.read64 (s.sp + 8#64)
  let a := (((s.writeReg64 .sp (s.sp + 32#64)).writeReg64 .x29 fp).writeReg64 .lr lr).advancePC
  have ea : (program base).evalInst instructions[8]! s = a := restore_return base s aligned r0 r1
  have fa := restore_projections s (s.sp + 32#64) fp lr
  have pe : a.pc = atSite base 9 := by
    rw [fa.1, pc]
    exact next_site base 8
  have imageA : loaded base a.mem := by rw [fa.2.1]; exact image
  exact ⟨a, ⟨fetched_effect base 8 s a image pc running ea, ⟨aligned, r0, r1⟩⟩,
    ⟨fetched_effect base 9 a _ imageA pe (fa.2.2.trans running) (finish_tail base s a ea), trivial⟩⟩

def PrologueFetched (base : BitVec 64) (s : State) : Prop :=
  ∃ a b, GrantedStep base 0 s a ∧ GrantedStep base 1 a b ∧
    GrantedStep base 2 b (prologue base s) ∧ GrantedStep base 3 (prologue base s) (firstCall base s)

def MiddleFetched (base : BitVec 64) (s : State) : Prop :=
  ∃ a b c, GrantedStep base 4 s a ∧ GrantedStep base 5 a b ∧
    GrantedStep base 6 b c ∧ GrantedStep base 7 c (secondCall base s)

def EpilogueFetched (base : BitVec 64) (s : State) : Prop :=
  ∃ a, GrantedStep base 8 s a ∧ GrantedStep base 9 a (epilogue base s)

def ProtectedReg (r : Reg) : Prop :=
  r ≠ .x0 ∧ r ≠ .x1 ∧ r ≠ .x2 ∧ r ≠ .x3 ∧ r ≠ .x29 ∧ r ≠ .lr ∧ r ≠ .sp

omit placement in
private theorem read_write_other (s : State) (r q : Reg) (value : BitVec 64)
    (apart : q ≠ r) :
    (s.writeReg64 r value).readReg64 q = s.readReg64 q := by
  cases r <;> cases q <;> simp_all [State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  split <;> try rfl
  all_goals split <;> simp_all

omit placement in
private theorem protected_write (s : State) (r : Reg) (keep : ProtectedReg r)
    (q : Reg) (touched : q = .x0 ∨ q = .x1 ∨ q = .x29 ∨ q = .lr ∨ q = .sp)
    (value : BitVec 64) : (s.writeReg64 q value).readReg64 r = s.readReg64 r := by
  apply read_write_other
  rintro rfl
  have ⟨h0, h1, _, _, h29, hl, hsp⟩ := keep
  rcases touched with rfl | rfl | rfl | rfl | rfl <;> contradiction

abbrev noStackAmbient (s : State) : State :=
  { VarintPut.ARM64.ambient s with sp := 0 }

omit placement in
private theorem read_after_setPC (s : State) (pc : BitVec 64) (r : Reg) :
    (s.setPC pc).readReg64 r = s.readReg64 r := by cases r <;> rfl

omit placement in
private theorem read_after_setMem (s : State) (m : Arm64.Memory) (r : Reg) :
    (s.setMem m).readReg64 r = s.readReg64 r := by cases r <;> rfl

omit placement in
private theorem ambient_setPC (s : State) (pc : BitVec 64) :
    noStackAmbient (s.setPC pc) = noStackAmbient s := rfl

omit placement in
private theorem ambient_setMem (s : State) (m : Arm64.Memory) :
    noStackAmbient (s.setMem m) = noStackAmbient s := rfl

omit placement in
private theorem ambient_write (s : State) (r : Reg) (v : BitVec 64) :
    noStackAmbient (s.writeReg64 r v) = noStackAmbient s := by
  cases r <;> simp [noStackAmbient, VarintPut.ARM64.ambient, State.writeReg64]

theorem first_effects (base : BitVec 64) (s : State) (entry : Entry base s) :
    noStackAmbient (firstCall base s) = noStackAmbient s ∧
      ∀ r, ProtectedReg r → (firstCall base s).readReg64 r = s.readReg64 r := by
  let p := prologue base s
  let stack := enterStack s
  obtain ⟨_, pc, _, _, _, _⟩ := prologue_stack base s entry.stack
  have branchPC : p.pc = atSite base 3 := by rw [pc, entry.pc]; rfl
  have w0 : s.mem.canWrite stack 8 = true := by simpa using entry.stack.writeSlot 0
  have w1 : s.mem.canWrite (stack + 8#64) 8 = true := by simpa using entry.stack.writeSlot 1
  let saved := (s.mem.write64 stack (s.readReg64 .x29)).write64 (stack + 8#64) (s.readReg64 .lr)
  have w2 : saved.canWrite (stack + 16#64) 8 = true :=
    prologue_write_permissions s entry.stack 2 (by decide) (by decide)
  have w3 : saved.canWrite (stack + 16#64 + 8#64) 8 = true := by
    simpa [BitVec.add_assoc] using prologue_write_permissions s entry.stack 3 (by decide) (by decide)
  unfold firstCall
  rw [(branch_writer base p).1 branchPC]
  dsimp only [p]
  rw [prefix_effect base s entry.stack.aligned w0 w1 w2 w3]
  constructor
  · rw [ambient_setPC, ambient_write, ambient_setPC, ambient_write, ambient_write, ambient_setMem]
  · intro r keep
    rw [read_after_setPC, protected_write _ r keep .lr (by simp), read_after_setPC,
      protected_write _ r keep .x29 (by simp), protected_write _ r keep .sp (by simp), read_after_setMem]

theorem serial_execution (base : BitVec 64) (s : State) (entry : Entry base s) :
    let c1 := firstCall base s
    ∃ f1 f2 final, let c2 := secondCall base f1
      VarintPut.ARM64.Run (writer base) c1 f1 ∧ VarintPut.ARM64.Run (writer base) c2 f2 ∧
      PrologueFetched base s ∧ MiddleFetched base f1 ∧ EpilogueFetched base f2 ∧
      final = epilogue base f2 ∧ final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧
      final.readReg64 .x29 = s.readReg64 .x29 ∧ final.readReg64 .lr = s.readReg64 .lr ∧
      final.readReg64 .x0 = 0 ∧ VarintPut.ARM64.Output c1 final.mem ∧
      VarintPut.ARM64.Output c2 final.mem ∧
      (∀ a, ¬Span (enterStack s) 32 a → ¬Span (s.readReg64 .x1) 48 a → final.mem.cells a = s.mem.cells a) ∧
      VarintPut.ARM64.value c1 = UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0)) ∧
      VarintPut.ARM64.value c2 = UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0 + 8#64)) ∧
      noStackAmbient final = noStackAmbient s ∧
      (∀ r, ProtectedReg r → final.readReg64 r = s.readReg64 r) ∧
      f1.pc = atSite base 4 ∧ f2.pc = atSite base 8 ∧ f1.sp = enterStack s ∧ f2.sp = enterStack s ∧
      c1.readReg64 .x0 = s.readReg64 .x0 ∧ c1.readReg64 .x1 = s.readReg64 .x1 ∧
      c2.readReg64 .x0 = s.readReg64 .x0 + 8#64 ∧ c2.readReg64 .x1 = s.readReg64 .x1 + 24#64 ∧
      VarintPut.ARM64.Entry (writer base) c2 ∧
      (VarintPut.ARM64.trace (writer base) c1).length +
        (VarintPut.ARM64.trace (writer base) c2).length + 10 ≤ 140 := by
  let c1 := firstCall base s
  obtain ⟨f1, run1, ret1, sp1, status1, _, regs1, _, out1, _, frame1, bound1, ambient1⟩ :=
    Writer.call (writer base) c1 (first_call_entry base s entry)
  let c2 := secondCall base f1
  obtain ⟨spC2, linkC2, memC2, inC2, outC2, entry2⟩ :=
    second_call_facts base s f1 entry ret1 sp1 status1 frame1
  obtain ⟨f2, run2, ret2, sp2, status2, _, regs2, zero2, out2, _, frame2, bound2, ambient2⟩ :=
    Writer.call (writer base) c2 entry2
  have stack1 : Memory.Agree f1.mem (prologue base s).mem (enterStack s) 32 :=
    first_result_agree entry frame1
      fun a stk ⟨i, hi, addr⟩ => entry.outputStack a ⟨i, by omega, addr⟩ stk
  have stack2 : Memory.Agree f2.mem f1.mem (enterStack s) 32 := by
    intro a stk
    rw [← memC2]
    apply frame2 a
    rw [outC2]
    intro member
    exact entry.outputStack a (subspan (offset := 24) (by decide) member) stk
  let final := epilogue base f2
  have result := epilogue_effect base s f2 entry.stack (sp2.trans spC2) (stack2.trans stack1)
  have finalMem : final.mem = f2.mem := by simp [final, result, State.setPC, State.writeReg64]
  have fromFirst : Memory.Agree final.mem f1.mem (c1.readReg64 .x1) 24 := by
    obtain ⟨_, _, _, _, firstOut, _⟩ := first_call_regs base s entry
    intro a part
    rw [finalMem, ← memC2]
    apply frame2
    rw [outC2]
    exact fun member => results_disjoint _ a (firstOut ▸ part) member
  have finalOut1 : VarintPut.ARM64.Output c1 final.mem := by
    constructor
    · intro i hi
      exact (fromFirst.atByte ⟨i, by omega⟩).trans (out1.1 i hi)
    · intro i hi
      have same := fromFirst.atByte ⟨8 + i, by omega⟩
      simp only [BitVec.ofNat_add, BitVec.add_assoc] at same ⊢
      exact same.trans (by simpa only [BitVec.add_assoc] using out1.2 i hi)
  obtain ⟨_, _, _, inC1, outC1, memC1⟩ := first_call_regs base s entry
  have sFrame (a : BitVec 64) (stackOutside : ¬Span (enterStack s) 32 a) :
      (prologue base s).mem.cells a = s.mem.cells a := by
    have one : Disjoint a 1 (enterStack s) 32 := by
      intro addr ⟨i, hi, atAddr⟩
      have eq : addr = a := by
        have zero : i = 0 := by omega
        simpa [zero] using atAddr
      rwa [eq]
    exact prologue_frame base s entry.stack one a ⟨0, by decide, (BitVec.add_zero _).symm⟩
  have fullFrame (a : BitVec 64) (stackOutside : ¬Span (enterStack s) 32 a)
      (outOutside : ¬Span (s.readReg64 .x1) 48 a) : final.mem.cells a = s.mem.cells a := by
    have notSecond : ¬Span (c2.readReg64 .x1) 24 a := by
      rw [outC2]
      exact fun part => outOutside (subspan (offset := 24) (by decide) part)
    have notFirst : ¬Span (c1.readReg64 .x1) 24 a := by
      rw [outC1]
      exact fun ⟨i, hi, eq⟩ => outOutside ⟨i, by omega, eq⟩
    rw [finalMem, frame2 _ notSecond, memC2, frame1 _ notFirst, memC1, sFrame a stackOutside]
  have firstValue : VarintPut.ARM64.value c1 = UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0)) := by
    unfold VarintPut.ARM64.value
    rw [inC1, memC1]
    apply congrArg UInt64.ofBitVec
    apply Memory.Agree.read64
    intro a input
    exact sFrame a fun stack => entry.inputStack a (by obtain ⟨i, hi, addr⟩ := input; exact ⟨i, by omega, addr⟩) stack
  have secondValue : VarintPut.ARM64.value c2 = UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0 + 8#64)) := by
    unfold VarintPut.ARM64.value
    rw [inC2, memC2]
    apply congrArg UInt64.ofBitVec
    apply Memory.Agree.read64
    intro a part
    have input := subspan (extent := 16) (offset := 8) (by decide) part
    have noFirstOut : ¬Span (c1.readReg64 .x1) 24 a := by
      rw [outC1]
      exact fun ⟨i, hi, eq⟩ => entry.inputOutput a input ⟨i, by omega, eq⟩
    rw [frame1 a noFirstOut, memC1, sFrame a (entry.inputStack a input)]
  have exec1 := first_call_regs base s entry
  have f1SP := sp1.trans exec1.1
  have f2SP := sp2.trans spC2
  have f1Aligned := (sp_alignment f1).mpr (f1SP ▸ enterStack_aligned s entry.stack.aligned)
  have f2Aligned := (sp_alignment f2).mpr (f2SP ▸ enterStack_aligned s entry.stack.aligned)
  have c2Image : loaded base f1.mem :=
    (first_result_agree entry frame1 (address := base) (size := 40)
      fun a code ⟨i, hi, eq⟩ => entry.outputWrapper a ⟨i, by omega, eq⟩ code).loaded
        ((prologue_frame base s entry.stack entry.stackWrapper).loaded entry.wrapperImage)
  have f2Image : loaded base f2.mem := by
    apply Memory.Agree.loaded (n := f1.mem) _ c2Image
    intro a code
    rw [← memC2]
    apply frame2
    rw [outC2]
    exact fun part => entry.outputWrapper a (subspan (offset := 24) (by decide) part) code
  have inputSlot : f1.mem.canRead (f1.sp + 16#64) 8 = true := by
    rw [f1SP, (stack1.subspan (offset := 16) (size := 8) (by decide)).canRead]
    exact prologue_read_grant base s entry.stack 2
  have outputSlot : f1.mem.canRead (f1.sp + 16#64 + 8#64) 8 = true := by
    rw [f1SP, BitVec.add_assoc, show 16#64 + 8#64 = 24#64 by decide, (stack1.subspan (offset := 24) (size := 8) (by decide)).canRead]
    exact prologue_read_grant base s entry.stack 3
  have frameSlot : f2.mem.canRead f2.sp 8 = true := by
    rw [f2SP]
    have agree : Memory.Agree f2.mem (prologue base s).mem (enterStack s) 8 :=
      fun a ⟨i, hi, eq⟩ => (stack2.trans stack1) a ⟨i, by omega, eq⟩
    rw [agree.canRead]
    simpa using prologue_read_grant base s entry.stack 0
  have linkSlot : f2.mem.canRead (f2.sp + 8#64) 8 = true := by
    rw [f2SP, ((stack2.trans stack1).subspan (offset := 8) (size := 8) (by decide)).canRead]
    exact prologue_read_grant base s entry.stack 1
  have running1 := status1.trans (exec1.2.2.1.trans entry.running)
  have running2 := status2.trans entry2.running
  have middle := middle_fetched base f1 c2Image (ret1.trans exec1.2.1) running1 f1Aligned inputSlot outputSlot
  have ending := epilogue_fetched base f2 f2Image (ret2.trans linkC2) running2 f2Aligned frameSlot linkSlot
  have c2Effect := second_call_effect base f1 f1Aligned (ret1.trans exec1.2.1) inputSlot outputSlot
  have middleAmbient : noStackAmbient c2 = noStackAmbient f1 := by
    change noStackAmbient (secondCall base f1) = _
    rw [c2Effect, ambient_setPC, ambient_write, ambient_write, ambient_write]
  have endAmbient : noStackAmbient final = noStackAmbient f2 := by
    change noStackAmbient (epilogue base f2) = _
    rw [result, ambient_setPC, ambient_write, ambient_write, ambient_write]
  have ambient : noStackAmbient final = noStackAmbient s :=
    endAmbient.trans ((congrArg (fun v : State => { v with sp := 0 }) ambient2).trans
      (middleAmbient.trans ((congrArg (fun v : State => { v with sp := 0 }) ambient1).trans (first_effects base s entry).1)))
  have preserved : ∀ r, ProtectedReg r → final.readReg64 r = s.readReg64 r := by
    intro r keeps
    have n0 := Ne.symm keeps.1
    have n2 := Ne.symm keeps.2.2.1
    have n3 := Ne.symm keeps.2.2.2.1
    have middleRegs : c2.readReg64 r = f1.readReg64 r := by
      change (secondCall base f1).readReg64 r = _
      rw [c2Effect, read_after_setPC, protected_write _ r keeps .lr (by simp),
        protected_write _ r keeps .x1 (by simp), protected_write _ r keeps .x0 (by simp)]
    change (epilogue base f2).readReg64 r = _
    rw [result, read_after_setPC, protected_write _ r keeps .lr (by simp), protected_write _ r keeps .x29 (by simp),
      protected_write _ r keeps .sp (by simp)]
    exact (regs2 r n0 n2 n3).trans (middleRegs.trans ((regs1 r n0 n2 n3).trans ((first_effects base s entry).2 r keeps)))
  refine ⟨f1, f2, final, run1, run2, prologue_fetched base s entry, middle, ending, rfl, ?_, ?_, ?_, ?_, ?_, finalOut1,
    finalMem.symm ▸ out2, fullFrame, firstValue, secondValue, ambient, preserved, ret1.trans exec1.2.1,
    ret2.trans linkC2, f1SP, f2SP, inC1, outC1, inC2, outC2, entry2, ?_⟩
  · simp [final, result, State.setPC]
  · simp [final, result, State.setPC, State.writeReg64]
  · simp [final, result, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  · simp [final, result, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  · simpa [final, result, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
      using zero2
  · change (VarintPut.ARM64.trace (writer base) c1).length +
      (VarintPut.ARM64.trace (writer base) c2).length + 10 ≤ 140
    omega

inductive Invocation (base : BitVec 64) : State → List Access → State → Prop where
  | done (s : State) : Invocation base s [] s
  | localStep {s after final : State} {i : Fin 10} {trace : List Access} :
      GrantedStep base i s after → Invocation base after trace final →
      Invocation base s (observe s instructions[i.val]! :: trace) final
  | writerStep {s after final : State} {trace : List Access} :
      VarintPut.ARM64.Run (writer base) s after → Invocation base after trace final →
      Invocation base s (VarintPut.ARM64.trace (writer base) s ++ trace) final

theorem combined_trace (base : BitVec 64) (s f1 f2 : State)
    (run1 : VarintPut.ARM64.Run (writer base) (firstCall base s) f1)
    (run2 : VarintPut.ARM64.Run (writer base) (secondCall base f1) f2)
    (prologue : PrologueFetched base s) (middle : MiddleFetched base f1) (ending : EpilogueFetched base f2)
    (bound : (VarintPut.ARM64.trace (writer base) (firstCall base s)).length +
      (VarintPut.ARM64.trace (writer base) (secondCall base f1)).length + 10 ≤ 140) :
    ∃ trace, Invocation base s trace (epilogue base f2) ∧ trace.length ≤ 140 := by
  obtain ⟨a, b, t0, t1, t2, t3⟩ := prologue
  obtain ⟨c, d, e, t4, t5, t6, t7⟩ := middle
  obtain ⟨f, t8, t9⟩ := ending
  let tail := Invocation.localStep t8 (Invocation.localStep t9 (.done _))
  let second := Invocation.writerStep run2 tail
  let body := Invocation.localStep t4 (Invocation.localStep t5
    (Invocation.localStep t6 (Invocation.localStep t7 second)))
  let first := Invocation.writerStep run1 body
  let all := Invocation.localStep t0 (Invocation.localStep t1
    (Invocation.localStep t2 (Invocation.localStep t3 first)))
  refine ⟨_, all, ?_⟩
  simp only [List.length_cons, List.length_append, List.length_nil]
  omega

theorem traced_execution (base : BitVec 64) (s : State) (entry : Entry base s) :
    ∃ intermediate final trace, Invocation base s trace final ∧ trace.length ≤ 140 ∧
      final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧ final.readReg64 .x29 = s.readReg64 .x29 ∧
      final.readReg64 .lr = s.readReg64 .lr ∧ final.readReg64 .x0 = 0 ∧
      VarintPut.ARM64.Output (firstCall base s) final.mem ∧
      VarintPut.ARM64.Output (secondCall base intermediate) final.mem ∧
      (∀ a, ¬Span (enterStack s) 32 a → ¬Span (s.readReg64 .x1) 48 a → final.mem.cells a = s.mem.cells a) ∧
      VarintPut.ARM64.value (firstCall base s) = UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0)) ∧
      VarintPut.ARM64.value (secondCall base intermediate) =
        UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0 + 8#64)) := by
  obtain ⟨f1, f2, final, run1, run2, start, middle, finish, rfl, pc, sp, fp, lr,
    status, first, second, frame, input1, input2, _, _, _, _, _, _, _, _, _, _, _, bound⟩ := serial_execution base s entry
  obtain ⟨trace, run, length⟩ := combined_trace base s f1 f2 run1 run2 start middle finish bound
  exact ⟨f1, epilogue base f2, trace, run, length, pc, sp, fp, lr, status, first, second, frame, input1, input2⟩

end Libp2p.MplexHeader.ARM64
