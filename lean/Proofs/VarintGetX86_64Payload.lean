import Proofs.VarintGetX86_64Terminal

namespace Libp2p.VarintGet.X86_64

open X86
open ShellSize.X86_64 (add_reg checked_branch conditional_branch)

def payloadSites : List Site := [11, 12, 13, 14, 15, 16, 17]

def copiedPayload (s : Cpu) : Cpu :=
  (s.setReg .d .rax (Value.trunc .d (s.regs.get .r10))).setRip (s.rip + 3)

def maskPayload (s : Cpu) : Cpu :=
  let out := Value.trunc .d (Value.trunc .d (s.regs.get .rax) &&& 127)
  ((s.undefBit.2.setFlags (Flags.logic .d out s.undefBit.1 s.flags)).setReg .d .rax out).setRip
    (s.rip + 3)

def shiftAmount (s : Cpu) : Nat :=
  Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8)

def addPayload (s : Cpu) : Cpu :=
  ((s.setFlags (Flags.add .q (s.regs.get .r8) (s.regs.get .rax) s.flags)).setReg .q .r8
    (s.regs.get .r8 + s.regs.get .rax)).setRip (s.rip + 3)

def incrementShift (s : Cpu) : Cpu :=
  ((s.setFlags (Flags.add .d (Value.trunc .d (s.regs.get .rcx)) 7 s.flags)).setReg .d .rcx
    (Flags.addResult .d (Value.trunc .d (s.regs.get .rcx)) 7)).setRip (s.rip + 3)

def highBit (s : Cpu) : Val := Value.trunc .d (Value.trunc .d (s.regs.get .r10) &&& 128)

def testContinuation (s : Cpu) : Cpu :=
  (s.undefBit.2.setFlags (Flags.logic .d (highBit s) s.undefBit.1 s.flags)).setRip (s.rip + 7)

def payloadState (s : Cpu) : Cpu :=
  let t := maskPayload (copiedPayload s)
  testContinuation (incrementShift (addPayload (shifted t (shiftAmount t))))

theorem payload_copy (s : Cpu) (run : s.ms = none) :
    stepAt 11 s = copiedPayload s := mov_d _ _ _ run

theorem payload_mask (s : Cpu) (run : s.ms = none) :
    stepAt 12 s = maskPayload s := and_d _ _ _ _ run

theorem payload_shift (s : Cpu) (run : s.ms = none) :
    stepAt 13 s = shifted s (shiftAmount s) := shift_rax _ run

theorem payload_add (s : Cpu) (run : s.ms = none) :
    stepAt 14 s = addPayload s := add_reg _ _ _ _ run

theorem payload_increase_shift (s : Cpu) (run : s.ms = none) :
    stepAt 15 s = incrementShift s := add_d _ _ _ _ run

theorem payload_test (s : Cpu) (run : s.ms = none) :
    stepAt 16 s = testContinuation s := test_imm _ _ _ _ _ run

@[simp] theorem shifted_pc (s : Cpu) (amount : Nat) :
    (shifted s amount).rip = s.rip + 3 := by
  unfold shifted
  split <;> rfl

@[simp] theorem shifted_running (s : Cpu) (amount : Nat) :
    (shifted s amount).ms = s.ms := by
  unfold shifted
  split <;> rfl

@[simp] theorem shifted_memory (s : Cpu) (amount : Nat) :
    (shifted s amount).mem = s.mem := by
  unfold shifted
  split <;> rfl

theorem payload_prefix (base : Val) (s : Cpu) (atPayload : ValidAt base 11 s) :
    ValidPath base payloadSites s ∧
      (replay (payloadSites.take 6) s).1 = payloadState s ∧
      ValidAt base 17 (payloadState s) := by
  obtain ⟨loaded, running, pc⟩ := atPayload
  let t₁ := copiedPayload s
  let t₂ := maskPayload t₁
  let t₃ := shifted t₂ (shiftAmount t₂)
  let t₄ := addPayload t₃
  let t₅ := incrementShift t₄
  let t₆ := testContinuation t₅
  have run₃ : t₃.ms = none := (shifted_running ..).trans running
  have step₀ : stepAt 11 s = t₁ := payload_copy _ running
  have step₁ : stepAt 12 t₁ = t₂ := payload_mask _ running
  have step₂ : stepAt 13 t₂ = t₃ := payload_shift _ running
  have step₃ : stepAt 14 t₃ = t₄ := payload_add _ run₃
  have step₄ : stepAt 15 t₄ = t₅ := payload_increase_shift _ run₃
  have step₅ : stepAt 16 t₅ = t₆ := payload_test _ run₃
  have mem₃ : t₃.mem = s.mem := shifted_memory ..
  have pc₃ : t₃.rip = s.rip + 3 + 3 + 3 := shifted_pc ..
  have valid₁ : ValidAt base 12 t₁ := ⟨loaded, running, by
    change s.rip + 3 = _
    rw [pc, BitVec.add_assoc]
    rfl⟩
  have valid₂ : ValidAt base 13 t₂ := ⟨loaded, running, by
    change s.rip + 3 + 3 = _
    simp only [pc, BitVec.add_assoc]
    rfl⟩
  have valid₃ : ValidAt base 14 t₃ := ⟨mem₃ ▸ loaded, run₃, by
    simp only [pc₃, pc, BitVec.add_assoc]
    rfl⟩
  have valid₄ : ValidAt base 15 t₄ := ⟨mem₃ ▸ loaded, run₃, by
    change t₃.rip + 3 = _
    simp only [pc₃, pc, BitVec.add_assoc]
    rfl⟩
  have valid₅ : ValidAt base 16 t₅ := ⟨mem₃ ▸ loaded, run₃, by
    change t₃.rip + 3 + 3 = _
    simp only [pc₃, pc, BitVec.add_assoc]
    rfl⟩
  have valid₆ : ValidAt base 17 t₆ := ⟨mem₃ ▸ loaded, run₃, by
    change t₃.rip + 3 + 3 + 7 = _
    simp only [pc₃, pc, BitVec.add_assoc]
    rfl⟩
  refine ⟨?_, ?_, valid₆⟩
  · simp only [payloadSites, ValidPath, step₀, step₁, step₂, step₃, step₄, step₅]
    exact ⟨⟨loaded, running, pc⟩, valid₁, valid₂, valid₃, valid₄, valid₅, valid₆, trivial⟩
  · simp only [payloadSites, List.take_succ_cons, List.take_zero, replay,
      step₀, step₁, step₂, step₃, step₄, step₅]
    rfl

theorem continuation_branch (base : Val) (s : Cpu)
    (running : s.ms = none) (pc : s.rip = base + 49) (target : canonical (base + 15) = true) :
    stepAt 17 (testContinuation s) =
      (testContinuation s).setRip (if Value.isZero .d (highBit s) then base + 58 else base + 15) := by
  change step ⟨.jcc .ne (-43), 2⟩ (testContinuation s) = _
  rw [conditional_branch _ _ _ _ (show (testContinuation s).ms = none from running)]
  have flags : Cc.eval .ne (testContinuation s).flags = !Value.isZero .d (highBit s) := rfl
  have branchPC : (testContinuation s).rip = base + 56 := by
    change s.rip + 7 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have back : base + 56 + 2#64 + (-43) = base + 15 := by
    simp only [BitVec.add_assoc]
    exact congrArg (base + ·) (show 56#64 + (2#64 + (-43)) = 15#64 by decide +kernel)
  rw [flags, branchPC, back]
  cases Value.isZero .d (highBit s)
  · exact checked_branch _ _ target
  · change (testContinuation s).setRip (base + 56 + 2#64) =
      (testContinuation s).setRip (base + 58)
    simp only [BitVec.add_assoc]
    rfl

theorem normal_terminator_jump (base : Val) (s : Cpu) (valid : ValidAt base 18 s)
    (target : canonical (base + 105) = true) :
    stepAt 18 s = s.setRip (base + 105) := by
  obtain ⟨_, running, pc⟩ := valid
  change step ⟨.jmp (.rel 45), 2⟩ s = _
  rw [jump_relative _ _ _ running, pc]
  simp only [BitVec.add_assoc]
  exact checked_branch _ _ target

end Libp2p.VarintGet.X86_64
