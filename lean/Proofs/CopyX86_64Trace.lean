import Proofs.CopyX86_64Steps
import Proofs.VarintLengthX86_64

namespace Libp2p.Copy.X86_64

open X86

theorem Run.trans {base : Val} {a b c : Cpu} {front back : List Site}
    (ab : Run base front a b) (bc : Run base back b c) :
    Run base (front ++ back) a c := by
  induction ab with
  | refl => exact bc
  | next one _ ih => exact .next one (ih bc)

theorem fetchStep {base : Val} {s : Cpu} (site : Site)
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (entry : s.rip = sitePC base site) :
    Run base [site] s (step instructions[site.val]! s) :=
  .next (.exec entry live (fetch_site base s site.val site.isLt loaded entry)) (.refl _)

private theorem and_full (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

set_option linter.unusedSimpArgs false in
theorem wordCompare (s : Cpu) (running : s.ms = none) :
    let t := step instructions[32]! s
    t.rip = s.rip + 4 ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.flags.cf = decide (s.regs.r10.toNat < 8) := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Regs.get, Cpu.setFlags, Cpu.setRip, Flags.sub, Flags.subCF,
    Flags.fromResult, Value.uval, Value.trunc, Size.mask, and_full]

set_option linter.unusedSimpArgs false in
theorem byteCompare (s : Cpu) (running : s.ms = none) :
    let t := step instructions[40]! s
    t.rip = s.rip + 3 ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.flags.zf = (s.regs.r10 == 0) := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Regs.get, Cpu.setFlags, Cpu.setRip, Flags.logic, Flags.fromResult,
    Value.isZero, Value.trunc, Size.mask, and_full]

set_option maxHeartbeats 900000 in
theorem wordLoopHead {base : Val} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (running : s.ms = none) (entry : s.rip = sitePC base 32)
    (jump : canonical (sitePC base 40) = true) :
    let a := step instructions[32]! s
    let t := step instructions[33]! a
    Run base [32, 33] s t ∧
      t.rip = sitePC base (if s.regs.r10.toNat < 8 then 40 else 34) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none := by
  let a := step instructions[32]! s
  have compare := wordCompare s running
  have aPC : a.rip = sitePC base 33 := by
    rw [show a.rip = _ from compare.1, entry]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  have first := fetchStep 32 loaded running entry
  have second := fetchStep 33 (s := a) (compare.2.2.1 ▸ loaded) compare.2.2.2.1 aPC
  refine ⟨first.trans second, ?_⟩
  have target : a.rip + 2#64 + 20#64 = sitePC base 40 := by
    rw [aPC]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  have next : a.rip + 2#64 = sitePC base 34 := by
    rw [aPC]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  change (step ⟨.jcc .b 20, 2⟩ a).rip = _ ∧
    (step ⟨.jcc .b 20, 2⟩ a).regs = s.regs ∧
    (step ⟨.jcc .b 20, 2⟩ a).mem = s.mem ∧ (step ⟨.jcc .b 20, 2⟩ a).ms = none
  have live : a.ms = none := compare.2.2.2.1
  have carry : a.flags.cf = decide (s.regs.r10.toNat < 8) := compare.2.2.2.2
  have noLock : (Op.jcc .b 20).lockIllegal = false := rfl
  by_cases small : s.regs.r10.toNat < 8
  · have effect : step ⟨.jcc .b 20, 2⟩ a = a.setRip (sitePC base 40) := by
      simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false,
        noLock, Cc.eval, carry, small, decide_true, if_true]
      change a.setRipChecked (a.rip + 2#64 + 20#64) = _
      rw [target]
      simp [Cpu.setRipChecked, Cpu.setRip, jump]
    rw [effect, if_pos small]
    exact ⟨rfl, compare.2.1, compare.2.2.1, live⟩
  · have effect : step ⟨.jcc .b 20, 2⟩ a = a.setRip (sitePC base 34) := by
      simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false,
        noLock, Cc.eval, carry, small, decide_false, next]
    rw [effect, if_neg small]
    exact ⟨rfl, compare.2.1, compare.2.2.1, live⟩

set_option maxHeartbeats 900000 in
theorem byteLoopHead {base : Val} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (running : s.ms = none) (entry : s.rip = sitePC base 40)
    (jump : canonical (sitePC base 48) = true) :
    let a := step instructions[40]! s
    let t := step instructions[41]! a
    Run base [40, 41] s t ∧
      t.rip = sitePC base (if s.regs.r10 = 0#64 then 48 else 42) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none := by
  let a := step instructions[40]! s
  have compare := byteCompare s running
  have aPC : a.rip = sitePC base 41 := by
    rw [show a.rip = _ from compare.1, entry]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  have first := fetchStep 40 loaded running entry
  have second := fetchStep 41 (s := a) (compare.2.2.1 ▸ loaded) compare.2.2.2.1 aPC
  refine ⟨first.trans second, ?_⟩
  have target : a.rip + 2#64 + 15#64 = sitePC base 48 := by
    rw [aPC]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  have next : a.rip + 2#64 = sitePC base 42 := by
    rw [aPC]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  change (step ⟨.jcc .e 15, 2⟩ a).rip = _ ∧
    (step ⟨.jcc .e 15, 2⟩ a).regs = s.regs ∧
    (step ⟨.jcc .e 15, 2⟩ a).mem = s.mem ∧ (step ⟨.jcc .e 15, 2⟩ a).ms = none
  have live : a.ms = none := compare.2.2.2.1
  have zeroFlag : a.flags.zf = (s.regs.r10 == 0) := compare.2.2.2.2
  have noLock : (Op.jcc .e 15).lockIllegal = false := rfl
  by_cases empty : s.regs.r10 = 0#64
  · have effect : step ⟨.jcc .e 15, 2⟩ a = a.setRip (sitePC base 48) := by
      have flag : a.flags.zf = true := by simp [zeroFlag, empty]
      simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false,
        noLock, Cc.eval, flag, if_true]
      change a.setRipChecked (a.rip + 2#64 + 15#64) = _
      rw [target]
      simp [Cpu.setRipChecked, Cpu.setRip, jump]
    rw [effect, if_pos empty]
    exact ⟨rfl, compare.2.1, compare.2.2.1, live⟩
  · have effect : step ⟨.jcc .e 15, 2⟩ a = a.setRip (sitePC base 42) := by
      have flag : a.flags.zf = false := by simp [zeroFlag, empty]
      simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false,
        noLock, Cc.eval, flag, Bool.false_eq_true, if_false, next]
    rw [effect, if_neg empty]
    exact ⟨rfl, compare.2.1, compare.2.2.1, live⟩

def Separated (base address : Val) (size : Nat) : Prop :=
  ∀ i < image.length, ∀ j < size,
    base + BitVec.ofNat 64 i ≠ address + BitVec.ofNat 64 j

set_option maxHeartbeats 650000 in
theorem retainImageWord {base address : Val} {memory : Mem} (value : Val)
    (loaded : ImageLoaded base memory) (separate : Separated base address 8) :
    ImageLoaded base (memory.writeSize .q address value) := by
  apply Eq.trans _ loaded
  unfold memoryImage
  apply List.map_congr_left
  intro i member
  have outside := Libp2p.VarintLength.X86_64.writeN_outside memory address (base + BitVec.ofNat 64 i) value 8
    (separate i (List.mem_range.mp member))
  exact congrArg UInt8.ofBitVec outside

theorem retainImageByte {base address : Val} {memory : Mem} (value : BitVec 8)
    (loaded : ImageLoaded base memory) (separate : Separated base address 1) :
    ImageLoaded base (memory.write address value) := by
  apply Eq.trans _ loaded
  unfold memoryImage
  apply List.map_congr_left
  intro i member
  have outside := separate i (List.mem_range.mp member) 0 (by decide)
  rw [show address + BitVec.ofNat 64 0 = address by simp] at outside
  exact congrArg UInt8.ofBitVec (Mem.read_write_ne _ _ _ _ outside)

set_option linter.unusedSimpArgs false in
theorem readPayloadWord (s : Cpu) (live : s.ms = none) :
    let t := step instructions[34]! s
    t.rip = s.rip + 3 ∧ t.regs = { s.regs with rcx := s.mem.readSize .q s.regs.rsi } ∧
      t.mem = s.mem ∧ t.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.readMem, Cpu.setRip,
    Regs.get, Regs.set, Ea.addr, Ea.offset, Value.trunc, Size.mask, Value.writeView, and_full]

set_option linter.unusedSimpArgs false in
theorem readPayloadByte (s : Cpu) (live : s.ms = none) :
    let t := step instructions[42]! s
    t.rip = s.rip + 2 ∧
      t.regs = { s.regs with rcx := Value.writeView .b s.regs.rcx (s.mem.readSize .b s.regs.rsi) } ∧
      t.mem = s.mem ∧ t.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.readMem, Cpu.setRip,
    Regs.get, Regs.set, Ea.addr, Ea.offset, Value.trunc, Size.mask, Value.writeView, and_full]

theorem wordBodyFetched {base : Val} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (live : s.ms = none) (entry : s.rip = sitePC base 34)
    (apart : Separated base s.regs.rdx 8) :
    Run base wordBody s (replay wordBody s) := by
  let a := step instructions[34]! s
  let b := step instructions[35]! a
  let c := step instructions[36]! b
  let d := step instructions[37]! c
  let e := step instructions[38]! d
  have readEffect := readPayloadWord s live
  have storeEffect := copyWord s live
  have cEffect := addWordSource b storeEffect.2.2.2
  have dEffect := addWordDestination c cEffect.2.2.2
  have eEffect := decrementWords d dEffect.2.2.2
  have aPC : a.rip = sitePC base 35 := by
    rw [show a.rip = _ from readEffect.1, entry]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  have bPC : b.rip = sitePC base 36 := by
    rw [show b.rip = _ from storeEffect.2.2.1, entry]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  have cPC : c.rip = sitePC base 37 := by
    rw [show c.rip = _ from cEffect.2.2.1, bPC]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  have dPC : d.rip = sitePC base 38 := by
    rw [show d.rip = _ from dEffect.2.2.1, cPC]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  have ePC : e.rip = sitePC base 39 := by
    rw [show e.rip = _ from eEffect.2.2.1, dPC]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  have aImage : ImageLoaded base a.mem := readEffect.2.2.1 ▸ loaded
  have bImage : ImageLoaded base b.mem :=
    storeEffect.1 ▸ retainImageWord (s.mem.readSize .q s.regs.rsi) loaded apart
  have cImage : ImageLoaded base c.mem := cEffect.2.1 ▸ bImage
  have dImage : ImageLoaded base d.mem := dEffect.2.1 ▸ cImage
  have eImage : ImageLoaded base e.mem := eEffect.2.1 ▸ dImage
  have one := fetchStep 34 loaded live entry
  have two := fetchStep 35 aImage readEffect.2.2.2 aPC
  have three := fetchStep 36 bImage storeEffect.2.2.2 bPC
  have four := fetchStep 37 cImage cEffect.2.2.2 cPC
  have five := fetchStep 38 dImage dEffect.2.2.2 dPC
  have six := fetchStep 39 eImage eEffect.2.2.2 ePC
  exact one.trans (two.trans (three.trans (four.trans (five.trans six))))

theorem byteBodyFetched {base : Val} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (live : s.ms = none) (entry : s.rip = sitePC base 42)
    (apart : Separated base s.regs.rdx 1) :
    Run base byteBody s (replay byteBody s) := by
  let a := step instructions[42]! s
  let b := step instructions[43]! a
  let c := step instructions[44]! b
  let d := step instructions[45]! c
  let e := step instructions[46]! d
  have readEffect := readPayloadByte s live
  have storeEffect := copyByte s live
  have cEffect := incrementByteSource b storeEffect.2.2.2
  have dEffect := incrementByteDestination c cEffect.2.2.2
  have eEffect := decrementBytes d dEffect.2.2.2
  have aPC : a.rip = sitePC base 43 := by
    rw [show a.rip = _ from readEffect.1, entry]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  have bPC : b.rip = sitePC base 44 := by
    rw [show b.rip = _ from storeEffect.2.2.1, entry]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  have cPC : c.rip = sitePC base 45 := by
    rw [show c.rip = _ from cEffect.2.2.1, bPC]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  have dPC : d.rip = sitePC base 46 := by
    rw [show d.rip = _ from dEffect.2.2.1, cPC]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  have ePC : e.rip = sitePC base 47 := by
    rw [show e.rip = _ from eEffect.2.2.1, dPC]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  have aImage : ImageLoaded base a.mem := readEffect.2.2.1 ▸ loaded
  have bImage : ImageLoaded base b.mem :=
    (copyByte_memory s live) ▸ retainImageByte (s.mem.read s.regs.rsi) loaded apart
  have cImage : ImageLoaded base c.mem := cEffect.2.1 ▸ bImage
  have dImage : ImageLoaded base d.mem := dEffect.2.1 ▸ cImage
  have eImage : ImageLoaded base e.mem := eEffect.2.1 ▸ dImage
  have one := fetchStep 42 loaded live entry
  have two := fetchStep 43 aImage readEffect.2.2.2 aPC
  have three := fetchStep 44 bImage storeEffect.2.2.2 bPC
  have four := fetchStep 45 cImage cEffect.2.2.2 cPC
  have five := fetchStep 46 dImage dEffect.2.2.2 dPC
  have six := fetchStep 47 eImage eEffect.2.2.2 ePC
  exact one.trans (two.trans (three.trans (four.trans (five.trans six))))

end Libp2p.Copy.X86_64
