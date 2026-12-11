import Proofs.ByteEqualityX86_64Loop
import Proofs.VarintLengthX86_64

namespace Libp2p.ByteEquality.X86_64

open X86

inductive ClearSite : Site → GPR → Nat → Prop where
  | initAcc : ClearSite 17 .r8 3
  | initByte : ClearSite 18 .r9 3
  | initResult : ClearSite 28 .rax 2
  | clearAcc : ClearSite 32 .r8 3
  | clearByte : ClearSite 33 .r9 3
  | clearResult : ClearSite 34 .rax 2

set_option linter.unusedSimpArgs false in
theorem clearEffect {i : Site} {reg : GPR} {size : Nat} (op : ClearSite i reg size)
    (s : Cpu) (live : s.ms = none) :
    let t := step instructions[i.val]! s
    t.rip = s.rip + BitVec.ofNat 64 size ∧ t.regs = s.regs.set reg 0 ∧
      t.mem = s.mem ∧ t.ms = none ∧ t.flags = Flags.logic .d 0 s.undefBit.1 s.flags := by
  rw [show instructions[i.val]! = ⟨.bin .xor .d (.reg reg) (.reg reg), size⟩ by cases op <;> rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask,
    Value.writeView]

theorem clearStep {i next : Site} {reg : GPR} {size : Nat} {base : Val} {s : Cpu}
    (op : ClearSite i reg size) (nextSite : offsets[i.val] + size = offsets[next.val])
    (image : ImageLoaded base s.mem) (live : s.ms = none) (entry : s.rip = sitePC base i) :
    let t := step instructions[i.val]! s
    Run base [i] s t ∧ t.rip = sitePC base next ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = s.regs.set reg 0 ∧ t.flags = Flags.logic .d 0 s.undefBit.1 s.flags := by
  obtain ⟨pc, regs, mem, alive, flags⟩ := clearEffect op s live
  rw [entry, fallThrough base size nextSite] at pc
  exact ⟨single i image live entry, pc, alive, mem, regs, flags⟩

private theorem narrow_isZero (a : BitVec 8) :
    (a.setWidth 64 &&& 4294967295#64 &&& 4294967295#64 &&& 4294967295#64 == 0#64) = decide (a = 0#8) := by
  have kernel : ∀ p : BitVec 8,
      (p.setWidth 64 &&& 4294967295#64 &&& 4294967295#64 &&& 4294967295#64 == 0#64) =
        decide (p = 0#8) := by decide +kernel
  exact kernel a

set_option linter.unusedSimpArgs false in
theorem testAcc (s : Cpu) (live : s.ms = none) (acc : BitVec 8)
    (known : s.regs.r8 = acc.zeroExtend 64) :
    let t := step instructions[29]! s
    t.rip = s.rip + 3 ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.flags.zf = decide (acc = 0#8) := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Regs.get, Cpu.setFlags, Cpu.setRip, Flags.logic, Flags.fromResult,
    Value.isZero, Value.trunc, Size.mask, known]
  exact narrow_isZero acc

set_option linter.unusedSimpArgs false in
theorem setResultBit (s : Cpu) (live : s.ms = none) (cleared : s.regs.rax = 0#64) :
    let t := step instructions[30]! s
    t.rip = s.rip + 3 ∧ t.regs = { s.regs with rax := if s.flags.zf then 1 else 0 } ∧
      t.mem = s.mem ∧ t.ms = none ∧ t.flags = s.flags := by
  by_cases zf : s.flags.zf = true <;>
    simp [instructions, step, Cpu.stopped, Op.lockIllegal, live, Cpu.writeOperand,
      Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask,
      Cc.eval, cleared, zf]

set_option linter.unusedSimpArgs false in
theorem storeResult (s : Cpu) (live : s.ms = none) :
    let t := step instructions[31]! s
    t.rip = s.rip + 3 ∧ t.regs = s.regs ∧ t.mem = s.mem.writeSize .q s.regs.rcx s.regs.rax ∧
      t.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Cpu.writeMem,
    Cpu.setRip, Regs.get, Ea.addr, Ea.offset, Value.trunc, Size.mask]
  rw [show s.regs.rax &&& 18446744073709551615#64 = s.regs.rax from BitVec.and_allOnes]

set_option linter.unusedSimpArgs false in
theorem rejectCode (s : Cpu) (live : s.ms = none) :
    let t := step instructions[36]! s
    t.rip = s.rip + 5#64 ∧ t.regs = { s.regs with rax := 1#64 } ∧
      t.mem = s.mem ∧ t.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
    Value.trunc, Size.mask, Value.writeView]

theorem returnFetched {base : Val} {s : Cpu} (good : Bool)
    (image : ImageLoaded base s.mem) (live : s.ms = none)
    (entry : s.rip = sitePC base (if good then 35 else 37))
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    let site : Site := if good then 35 else 37
    ∃ t, Run base [site] s t ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧
      t.regs = { s.regs with rsp := s.regs.rsp + 8#64 } ∧ t.mem = s.mem ∧ t.ms = none ∧ t.flags = s.flags := by
  let site : Site := if good then 35 else 37
  have op : instructions[site.val]! = ⟨.ret, 1⟩ := by cases good <;> rfl
  have effect := Libp2p.VarintLength.X86_64.return_effect s live target
  refine ⟨_, single site image live entry, ?_⟩
  change (step instructions[site.val]! s).rip = _ ∧ _
  rw [op]
  refine ⟨effect.1, effect.2.2.1, effect.2.1, effect.2.2.2, ?_⟩
  simp [step, Cpu.stopped, Op.lockIllegal, live, Cpu.setReg, Cpu.readMem, Regs.get, Regs.set,
    target, Value.writeView]

theorem rejected {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none)
    (entry : s.rip = sitePC base 36)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ∃ t, Run base [36, 37] s t ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧
      t.regs = { s.regs with rax := 1#64, rsp := s.regs.rsp + 8#64 } ∧
      t.mem = s.mem ∧ t.ms = none := by
  let a := step instructions[36]! s
  obtain ⟨rip, regs, mem, running⟩ := rejectCode s live
  have atReturn : a.rip = sitePC base 37 := by
    rw [show a.rip = _ from rip, entry]
    exact fallThrough base 5 rfl
  have word : canonical (a.mem.readSize .q a.regs.rsp) = true := by
    rw [show a.mem = _ from mem, show a.regs = _ from regs]
    exact target
  obtain ⟨t, ret, returned, finalRegs, finalMem, finalLive, _⟩ :=
    returnFetched false (mem ▸ image) running atReturn word
  refine ⟨t, (single 36 image live entry).trans ret, ?_, ?_, finalMem.trans mem, finalLive⟩
  · rw [returned, show a.mem = _ from mem, show a.regs = _ from regs]
  · rw [finalRegs, show a.regs = _ from regs]

theorem retainImage {base address : Val} {memory : Mem} (value : Val)
    (loaded : ImageLoaded base memory) (separate : CodeApart base address) :
    ImageLoaded base (memory.writeSize .q address value) := by
  apply Eq.trans _ loaded
  unfold memoryImage
  apply List.map_congr_left
  intro i member
  exact congrArg UInt8.ofBitVec (Libp2p.VarintLength.X86_64.writeN_outside memory address
    (base + BitVec.ofNat 64 i) value 8 (separate i (List.mem_range.mp member)))

theorem returnWord {memory : Mem} {stack out : Val} (value : Val)
    (apart : ReturnApart stack out) :
    (memory.writeSize .q out value).readSize .q stack = memory.readSize .q stack := by
  apply Mem.readN_congr
  intro i inside
  exact Libp2p.VarintLength.X86_64.writeN_outside memory out _ value 8 (apart i inside)

set_option maxHeartbeats 2400000 in
theorem successful {base : Val} {s : Cpu} (acc : BitVec 8) (resident : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = sitePC base 28) (accValue : s.regs.r8 = acc.zeroExtend 64)
    (codeApart : CodeApart base s.regs.rcx) (returnApart : ReturnApart s.regs.rsp s.regs.rcx)
    (returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ∃ t, Run base [28, 29, 30, 31, 32, 33, 34, 35] s t ∧
      t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧
      t.mem = s.mem.writeSize .q s.regs.rcx (if acc = 0#8 then 1 else 0) ∧
      t.regs = { s.regs with rsp := s.regs.rsp + 8, rax := 0, r8 := 0, r9 := 0 } ∧
      clearedFlags t.flags := by
  obtain ⟨init, at29, live29, mem29, regs29, _⟩ :=
    clearStep (next := 29) .initResult rfl resident live pc
  generalize ha : step instructions[(28 : Site).val]! s = a at init at29 live29 mem29 regs29
  clear ha
  change a.rip = sitePC base 29 at at29
  change a.mem = s.mem at mem29
  change a.regs = s.regs.set .rax 0 at regs29
  have aAcc : a.regs.r8 = acc.zeroExtend 64 := by rw [show a.regs = _ from regs29]; exact accValue
  have test := single 29 (mem29 ▸ resident) live29 at29
  obtain ⟨bRip, bRegs, bMem, bLive, bFlag⟩ := testAcc a live29 acc aAcc
  change Run base [29] a (step instructions[29]! a) at test
  generalize hb : step instructions[29]! a = b at test bRip bRegs bMem bLive bFlag
  clear hb
  have bPC : b.rip = sitePC base 30 := by rw [show b.rip = _ from bRip, at29]; exact fallThrough base 3 rfl
  have bZero : b.regs.rax = 0#64 := by rw [show b.regs = _ from bRegs, show a.regs = _ from regs29]; rfl
  have result := single 30 (bMem ▸ mem29 ▸ resident) bLive bPC
  obtain ⟨cRip, cRegs, cMem, cLive, _⟩ := setResultBit b bLive bZero
  change Run base [30] b (step instructions[30]! b) at result
  generalize hc : step instructions[30]! b = c at result cRip cRegs cMem cLive
  clear hc
  have cPC : c.rip = sitePC base 31 := by rw [show c.rip = _ from cRip, bPC]; exact fallThrough base 3 rfl
  have cValues : c.regs = { s.regs with rax := if acc = 0#8 then 1 else 0 } := by
    rw [show c.regs = _ from cRegs, show b.regs = _ from bRegs, show a.regs = _ from regs29,
      show b.flags.zf = _ from bFlag]
    by_cases zero : acc = 0#8 <;> simp [zero, Regs.set]
  have write := single 31 (cMem ▸ bMem ▸ mem29 ▸ resident) cLive cPC
  obtain ⟨dRip, dRegs, dMem, dLive⟩ := storeResult c cLive
  change Run base [31] c (step instructions[31]! c) at write
  generalize hd : step instructions[31]! c = d at write dRip dRegs dMem dLive
  clear hd
  have dPC : d.rip = sitePC base 32 := by rw [show d.rip = _ from dRip, cPC]; exact fallThrough base 3 rfl
  have stored : d.mem = s.mem.writeSize .q s.regs.rcx (if acc = 0#8 then 1 else 0) := by
    rw [show d.mem = _ from dMem, cMem, bMem, mem29, cValues]
  have loaded : ImageLoaded base d.mem := stored ▸ retainImage _ resident codeApart
  obtain ⟨clrA, at33, live33, mem33, regs33, _⟩ := clearStep (next := 33) .clearAcc rfl loaded dLive dPC
  generalize hf : step instructions[(32 : Site).val]! d = f at clrA at33 live33 mem33 regs33
  clear hf
  obtain ⟨clrB, at34, live34, mem34, regs34, _⟩ :=
    clearStep (next := 34) .clearByte rfl (mem33 ▸ loaded) live33 at33
  generalize hg : step instructions[(33 : Site).val]! f = g at clrB at34 live34 mem34 regs34
  clear hg
  obtain ⟨clrR, at35, live35, mem35, regs35, flags35⟩ :=
    clearStep (next := 35) .clearResult rfl (mem34 ▸ mem33 ▸ loaded) live34 at34
  generalize he : step instructions[(34 : Site).val]! g = e at clrR at35 live35 mem35 regs35 flags35
  clear he
  change f.mem = d.mem at mem33
  change g.mem = f.mem at mem34
  change e.mem = g.mem at mem35
  change f.regs = d.regs.set .r8 0 at regs33
  change g.regs = f.regs.set .r9 0 at regs34
  change e.regs = g.regs.set .rax 0 at regs35
  have eWord : e.mem.readSize .q e.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    rw [show e.mem = _ from mem35, mem34, mem33, stored, show e.regs = _ from regs35, regs34,
      regs33, dRegs, cValues]
    exact returnWord _ returnApart
  have goodReturn : canonical (e.mem.readSize .q e.regs.rsp) = true := eWord ▸ returnCanonical
  obtain ⟨t, ret, tRip, tRegs, tMem, tLive, tFlags⟩ :=
    returnFetched true (s := e) (mem35 ▸ mem34 ▸ mem33 ▸ loaded) live35 at35 goodReturn
  refine ⟨t, init.trans (test.trans (result.trans (write.trans (clrA.trans (clrB.trans (clrR.trans ret)))))),
    tRip.trans eWord, tLive, ?_, ?_, ?_⟩
  · exact tMem.trans (mem35.trans (mem34.trans (mem33.trans stored)))
  · rw [tRegs, show e.regs = _ from regs35, regs34, regs33, dRegs, cValues]
    rfl

  · rw [tFlags, flags35]
    simp [clearedFlags, Flags.logic, Flags.fromResult, Value.msb, Value.parity8, Value.isZero, Value.trunc, Size.mask]

end Libp2p.ByteEquality.X86_64
