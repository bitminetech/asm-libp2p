import Proofs.PeerX86_64Call
import Proofs.PeerReference
import Proofs.CopyX86_64Shadow
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.Peer.X86_64

open X86
open MplexHeader (Disjoint Span)
open MplexHeader.X86_64.Memory (Agree)

variable [placement : Placement]

def loadFinish (s : Cpu) (dst : GPR) (disp : Val) : Cpu :=
  (s.setReg .q dst (s.mem.readSize .q (s.regs.rsp + disp))).setRip (s.rip + 5#64)

def testRax (s : Cpu) : Cpu :=
  (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip + 3)

def zeroFinish (s : Cpu) (reg : GPR) : Cpu :=
  ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d reg 0).setRip (s.rip + 2)

def addRax (s : Cpu) : Cpu :=
  ((s.setReg .q .rcx (s.regs.rcx + s.regs.rax)).setFlags
    (Flags.add .q s.regs.rcx s.regs.rax s.flags)).setRip (s.rip + 3)

def compareState (s : Cpu) : Cpu :=
  (s.setFlags (Flags.sub .d (s.mem.readSize .d (s.regs.rcx + 4#64)) 1 s.flags)).setRip
    (s.rip + 4)

def selectState (s : Cpu) : Cpu :=
  (s.setReg .q .rax (if s.flags.zf then s.regs.rax else s.regs.rdx)).setRip (s.rip + 4)

set_option linter.unusedSimpArgs false in
omit placement in
theorem load_finish (s : Cpu) (live : s.ms = none) (dst : GPR) (disp : Val) :
    step ⟨.mov .q (.reg dst) (.mem {base := some .rsp, disp}), 5⟩ s = loadFinish s dst disp := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Ea.addr, Ea.offset, Regs.get, loadFinish]

set_option linter.unusedSimpArgs false in
omit placement in
theorem test_rax (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s = testRax s := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Regs.get, Value.trunc, Size.mask, testRax]
  have mask (a : Val) : a &&& 18446744073709551615#64 = a := BitVec.and_allOnes
  simp [mask]

omit placement in
theorem test_zero (s : Cpu) : (testRax s).flags.zf = (s.regs.rax == 0) := by
  simp [testRax, Cpu.setRip, Cpu.setFlags, Flags.logic, Flags.fromResult, Value.isZero,
    ]

set_option linter.unusedSimpArgs false in
omit placement in
theorem zero_finish (s : Cpu) (live : s.ms = none) (dst : GPR) :
    step ⟨.bin .xor .d (.reg dst) (.reg dst), 2⟩ s = zeroFinish s dst := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Value.trunc, Size.mask, zeroFinish]

set_option linter.unusedSimpArgs false in
omit placement in
theorem add_rax (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .rcx) (.reg .rax), 3⟩ s = addRax s := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setRip, Cpu.setReg, Cpu.setFlags,
    Regs.get, Value.writeView, Value.trunc, Size.mask, addRax, Flags.add, Flags.addResult]
  have mask (a : Val) : a &&& 18446744073709551615#64 = a := BitVec.and_allOnes
  simp [mask]

set_option linter.unusedSimpArgs false in
omit placement in
theorem cmp_state (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .cmp .d (.mem {base := some .rcx, disp := 4}) (.imm 1), 4⟩ s = compareState s := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask, compareState]

set_option linter.unusedSimpArgs false in
omit placement in
theorem select_state (s : Cpu) (live : s.ms = none) :
    step ⟨.cmov .ne .q .rax (.reg .rdx), 4⟩ s = selectState s := by
  by_cases equal : s.flags.zf = true <;>
    simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.getReg, Cc.eval,
      Regs.get, selectState, equal]

omit placement in
theorem branch_absent (s : Cpu) (live : s.ms = none) :
    step ⟨.jcc .e 18, 2⟩ s =
      if s.flags.zf then s.setRipChecked (s.rip + 2#64 + 18#64) else s.setRip (s.rip + 2#64) := by
  by_cases equal : s.flags.zf = true <;>
    simp [step, Cpu.stopped, live, Op.lockIllegal, Cc.eval, equal]

omit placement in
theorem leaf_agree {base : Val} {s : Cpu} {g : Geometry} {p : Val} {n : Nat}
    (apart : Disjoint p n (privateStack s) 104) : Agree (leafMemory base s g) s.mem p n :=
  Agree.writeWord (spent_agree base s apart) (fun a data tmp => apart a data (slot_in_frame s 7 a tmp))

omit placement in
theorem cached (base : Val) (s : Cpu) (g : Geometry) (i : StackWord) (noTemp : i ≠ 7) :
    (leafMemory base s g).readSize .q (slot s i) = saved base s i := by
  have same : Agree (leafMemory base s g) (spent base s) (slot s i) 8 :=
    Agree.writeWord (fun _ _ => rfl) (slots_apart s i 7 noTemp)
  exact (Mem.readN_congr _ _ _ 8 (fun j h => same _ ⟨j,h,rfl⟩)).trans
    (spent_read base s i noTemp)

omit placement in
theorem raw_cached (base : Val) (s : Cpu) (g : Geometry) :
    (leafMemory base s g).readSize .q (slot s 7) = rawResult s g :=
  readSize_writeSize_q _ _ _

omit placement in
theorem upper_word (m : Mem) (a : Val) :
    m.readSize .d (a + 4#64) = m.readSize .q a >>> 32 := by
  change m.readN (a + 4#64) 4 = m.readN a 8 >>> 32
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases low : i < 32
  · let lane := i / 8
    let bit := i % 8
    have laneLt : lane < 4 := by dsimp [lane]; omega
    have bitLt : bit < 8 := Nat.mod_lt _ (by decide)
    have splitIndex : i = 8 * lane + bit := by dsimp [lane, bit]; omega
    have left := congrArg (fun w : BitVec 8 => w.getLsbD bit)
      (Copy.X86_64.readN_byte_lane m (a + 4#64) (size := 4) (lane := lane) laneLt (by decide))
    have right := congrArg (fun w : BitVec 8 => w.getLsbD bit)
      (Copy.X86_64.readN_byte_lane m a (size := 8) (lane := 4 + lane) (by omega) (by decide))
    simp only [BitVec.getLsbD_setWidth, bitLt, decide_true, Bool.true_and,
      BitVec.getLsbD_ushiftRight] at left right
    rw [BitVec.getLsbD_ushiftRight, splitIndex, left,
      show 32 + (8 * lane + bit) = 8 * (4 + lane) + bit by omega, right,
      BitVec.ofNat_add, ← BitVec.add_assoc]
  · have bound : 64 ≤ 32 + i := by omega
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge _ _ bound]
    simp only [Mem.readN, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth]
    have b0 (x : Nat) (h : 8 ≤ x) (b : BitVec 8) : b.getLsbD x = false :=
      BitVec.getLsbD_of_ge _ _ h
    have zero (k : Nat) : (0 : Val).getLsbD k = false := by
      change (0#64).getLsbD k = false
      exact BitVec.getLsbD_zero
    simp only [b0 i (by omega), b0 (i-8) (by omega), b0 (i-8-8) (by omega),
      b0 (i-8-8-8) (by omega), zero, Bool.and_false, Bool.or_self]

omit placement in
theorem cmp_zero (s : Cpu) (value : Val) (head : s.mem.readSize .d (s.regs.rcx + 4#64) = value)
    (bound : value.toNat < 2^32) : (compareState s).flags.zf = (value == 1#64) := by
  have narrow : Value.trunc .d value = value := by
    rw [ShellAddress.X86_64.dword]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt value.isLt]
  let a := s.setReg .q .rax value
  have same := ShellAddress.X86_64.cc32 a .rax 1 4
  change (Flags.sub .d (Value.trunc .d value) (Value.trunc .d 1) s.flags).zf =
    (value.setWidth 32 == (1#64).setWidth 32) at same
  change (Flags.sub .d (s.mem.readSize .d (s.regs.rcx + 4#64)) 1 s.flags).zf = _
  rw [head]
  calc
    _ = (value.setWidth 32 == (1#64).setWidth 32) := by rw [narrow] at same; exact same
    _ = _ := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      constructor
      · intro equal
        have wide := congrArg (BitVec.setWidth 64) equal
        simpa only [← ShellAddress.X86_64.dword, narrow] using wide
      · intro equal
        rw [equal]

end Libp2p.Peer.X86_64
