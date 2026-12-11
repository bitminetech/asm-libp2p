import Models.CopyARM64Trace
import Proofs.CopyARM64Steps
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.Copy.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (write64_outside write8_perm)

theorem Observed.trans {base : Word} {a b c : State} {first rest : List Event}
    (ab : Observed base first a b) (bc : Observed base rest b c) :
    Observed base (first ++ rest) a c := by
  induction ab with
  | done => exact bc
  | step h _ ih => exact .step h (ih bc)

theorem observe {base : Word} {s : State} (site : Site)
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base site) :
    Observed base [(s.pc, accessAt s site)] s ((program base).evalInst instructions[site.val]! s) := by
  have one := step_instruction loaded running site pc
  simpa [getElem!_pos instructions site.val (show site.val < instructions.length from site.isLt)]
    using (Observed.step one (Observed.done _))

def Separated (base address : Word) (size : Nat) : Prop :=
  ∀ site : Site, ∀ i : Fin 4, ∀ j < size,
    sitePC base site + BitVec.ofNat 64 i.val ≠ address + BitVec.ofNat 64 j

theorem retainImageWord {base address : Word} {m : Arm64.Memory} (word : Word)
    (loaded : ImageLoaded base m) (separate : Separated base address 8) :
    ImageLoaded base (m.write64 address word) := by
  intro site
  let pc := sitePC base site
  obtain ⟨aligned, executable, known⟩ := loaded site
  change m.canExec pc 4 = true at executable
  change m.read32 pc = words[site.val]! at known
  have cell (j : Fin 4) :=
    write64_outside m address (pc + BitVec.ofNat 64 j.val) word
      (fun i => separate site j i.val i.isLt)
  have h0 : (m.write64 address word).cells (pc + 0#64) = m.cells (pc + 0#64) := cell 0
  have h1 : (m.write64 address word).cells (pc + 1#64) = m.cells (pc + 1#64) := cell 1
  have h2 : (m.write64 address word).cells (pc + 2#64) = m.cells (pc + 2#64) := cell 2
  have h3 : (m.write64 address word).cells (pc + 3#64) = m.cells (pc + 3#64) := cell 3
  simp only [BitVec.add_zero] at h0
  refine ⟨aligned, ?_, ?_⟩
  · change (m.write64 address word).canExec pc 4 = true
    simpa [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc, h0, h1, h2, h3]
      using executable
  · change (m.write64 address word).read32 pc = _
    simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using known

theorem retainImageByte {base address : Word} {m : Arm64.Memory} (byte : BitVec 8)
    (loaded : ImageLoaded base m) (separate : Separated base address 1) :
    ImageLoaded base (m.write8 address byte) := by
  intro site
  let pc := sitePC base site
  obtain ⟨aligned, executable, known⟩ := loaded site
  change m.canExec pc 4 = true at executable
  change m.read32 pc = words[site.val]! at known
  have unchanged (i : Fin 4) : (m.write8 address byte).read8 (pc + BitVec.ofNat 64 i.val) =
      m.read8 (pc + BitVec.ofNat 64 i.val) := by
    have apart : pc + BitVec.ofNat 64 i.val ≠ address := by simpa using separate site i 0 (by decide)
    simp [Memory.write8, Memory.read8, apart]
  refine ⟨aligned, ?_, ?_⟩
  · change (m.write8 address byte).canExec pc 4 = true
    simpa [Memory.canExec, Memory.allPerm, write8_perm, BitVec.add_assoc] using executable
  · change (m.write8 address byte).read32 pc = _
    have h0 : (m.write8 address byte).read8 pc = m.read8 pc := by
      simpa only [show BitVec.ofNat 64 (0 : Fin 4).val = 0#64 from rfl, BitVec.add_zero]
        using unchanged 0
    have h1 : (m.write8 address byte).read8 (pc + 1#64) = m.read8 (pc + 1#64) := unchanged 1
    have h2 : (m.write8 address byte).read8 (pc + 2#64) = m.read8 (pc + 2#64) := unchanged 2
    have h3 : (m.write8 address byte).read8 (pc + 3#64) = m.read8 (pc + 3#64) := unchanged 3
    simp only [Memory.read32, BitVec.add_zero] at known ⊢
    rw [h0, h1, h2, h3]
    exact known

theorem observeWord {base : Word} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = sitePC base 31)
    (canRead : s.mem.canRead (s.readReg64 .x1) 8 = true) :
    let t := (program base).evalInst instructions[32]!
      ((program base).evalInst instructions[31]! s)
    Observed base [(sitePC base 31, [⟨s.readReg64 .x1, 8, false⟩]),
      (sitePC base 32, [⟨s.readReg64 .x2, 8, true⟩])] s t := by
  let loaded := ((s.writeReg64 .x1 (s.readReg64 .x1 + 8)).writeReg64 .x4 (s.mem.read64 (s.readReg64 .x1))).advancePC
  have state := loadWord base s canRead
  have first := observe 31 image live entry
  change Observed base [(s.pc, accessAt s 31)] s ((program base).evalInst instructions[31]! s) at first
  have next : loaded.pc = sitePC base 32 := by
    change s.pc + 4#64 = _
    rw [entry]
    simp [sitePC, BitVec.add_assoc]
    rfl
  have sameMem : loaded.mem = s.mem := rfl
  have sameStatus : loaded.status = s.status := rfl
  have second := observe 32 (sameMem ▸ image) (sameStatus ▸ live) next
  dsimp only
  rw [state] at first ⊢
  rw [entry] at first
  rw [next] at second
  exact first.trans second

theorem observeByte {base : Word} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = sitePC base 36)
    (canRead : s.mem.canRead (s.readReg64 .x1) 1 = true) :
    let t := (program base).evalInst instructions[37]!
      ((program base).evalInst instructions[36]! s)
    Observed base [(sitePC base 36, [⟨s.readReg64 .x1, 1, false⟩]),
      (sitePC base 37, [⟨s.readReg64 .x2, 1, true⟩])] s t := by
  let loaded := ((s.writeReg64 .x1 (s.readReg64 .x1 + 1)).writeReg64 .x4 ((s.mem.read8 (s.readReg64 .x1)).zeroExtend 64)).advancePC
  have state := loadByte base s canRead
  have first := observe 36 image live entry
  change Observed base [(s.pc, accessAt s 36)] s ((program base).evalInst instructions[36]! s) at first
  have next : loaded.pc = sitePC base 37 := by
    change s.pc + 4#64 = _
    rw [entry]
    simp [sitePC, BitVec.add_assoc]
    rfl
  have sameMem : loaded.mem = s.mem := rfl
  have sameStatus : loaded.status = s.status := rfl
  have second := observe 37 (sameMem ▸ image) (sameStatus ▸ live) next
  dsimp only
  rw [state] at first ⊢
  rw [entry] at first
  rw [next] at second
  exact first.trans second

end Libp2p.Copy.ARM64

namespace Libp2p.Copy.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags)

theorem wordLoopHead {base : Word} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = sitePC base 29) :
    let tested := (program base).evalInst instructions[29]! s
    let after := (program base).evalInst instructions[30]! tested
    Observed base [(sitePC base 29, []), (sitePC base 30, [])] s after ∧
    after.pc = (if (s.readReg64 .x3).toNat < 8 then sitePC base 35 else sitePC base 31) ∧
    after.regs = s.regs ∧ after.mem = s.mem ∧ after.status = s.status := by
  let tested := (s.setPState (compareFlags (s.readReg64 .x3) 8)).advancePC
  have test : (program base).evalInst instructions[29]! s = tested := rfl
  have next : tested.pc = sitePC base 30 := by
    change s.pc + 4#64 = _
    rw [entry]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  have alive : tested.status = .Running := live
  have preserved : ImageLoaded base tested.mem := image
  have first := observe 29 image live entry
  have second := observe 30 preserved alive next
  have trail : Observed base [(sitePC base 29, []), (sitePC base 30, [])] s
      ((program base).evalInst instructions[30]! tested) := by
    rw [entry] at first
    rw [next] at second
    exact first.trans second
  dsimp only
  rw [test]
  refine ⟨trail, ?_⟩
  have effect := wordGuard base s
  change (program base).evalInst instructions[30]! tested = _ at effect
  rw [test] at effect
  rw [effect]
  by_cases small : (s.readReg64 .x3).toNat < 8
  · simp only [if_pos small, tested, State.setPC, State.setPState, State.advancePC, entry,
      sitePC, BitVec.add_assoc, and_true]
    rfl
  · simp only [if_neg small, tested, State.setPC, State.setPState, State.advancePC, entry,
      sitePC, BitVec.add_assoc, and_true]
    rfl

theorem byteLoopHead {base : Word} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = sitePC base 35) :
    let after := (program base).evalInst instructions[35]! s
    Observed base [(sitePC base 35, [])] s after ∧
    after.pc = (if s.readReg64 .x3 = 0#64 then sitePC base 40 else sitePC base 36) ∧
    after.regs = s.regs ∧ after.mem = s.mem ∧ after.status = s.status := by
  have first := observe 35 image live entry
  rw [entry] at first
  refine ⟨first, ?_⟩
  dsimp only
  rw [byteGuard]
  by_cases empty : s.readReg64 .x3 = 0#64
  · simp only [if_pos empty, State.setPC, entry, sitePC, BitVec.add_assoc, and_true]
    rfl
  · simp only [if_neg empty, State.advancePC, entry, sitePC, BitVec.add_assoc, and_true]
    rfl

theorem wordLoopTail {base : Word} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = sitePC base 33) :
    let decremented := (program base).evalInst instructions[33]! s
    let after := (program base).evalInst instructions[34]! decremented
    Observed base [(sitePC base 33, []), (sitePC base 34, [])] s after ∧
    after.pc = sitePC base 29 ∧ after.mem = s.mem ∧ after.status = s.status ∧
    after.readReg64 .x1 = s.readReg64 .x1 ∧ after.readReg64 .x2 = s.readReg64 .x2 ∧
    after.readReg64 .x3 = s.readReg64 .x3 - 8#64 := by
  let reduced := (s.writeReg64 .x3 (s.readReg64 .x3 - 8#64)).advancePC
  have effect : (program base).evalInst instructions[33]! s = reduced := subWord base s
  have next : reduced.pc = sitePC base 34 := by
    change s.pc + 4#64 = _
    rw [entry]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  have alive : reduced.status = .Running := live
  have preserved : ImageLoaded base reduced.mem := image
  have first := observe 33 image live entry
  have second := observe 34 preserved alive next
  rw [entry] at first
  rw [next] at second
  have trail : Observed base [(sitePC base 33, []), (sitePC base 34, [])] s
      ((program base).evalInst instructions[34]! reduced) := by
    change Observed base [(sitePC base 33, [])] s ((program base).evalInst instructions[33]! s)
      at first
    rw [effect] at first
    exact first.trans second
  dsimp only
  rw [effect]
  refine ⟨trail, ?_⟩
  have jump : (program base).evalInst instructions[34]! reduced =
      reduced.setPC (reduced.pc + (-20#64)) := rfl
  rw [jump, next]
  simp [reduced, State.readReg64, State.writeReg64, State.setPC, State.advancePC,
    RegFile.read, RegFile.write, sitePC, BitVec.add_assoc]
  rfl

theorem byteLoopTail {base : Word} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = sitePC base 38) :
    let decremented := (program base).evalInst instructions[38]! s
    let after := (program base).evalInst instructions[39]! decremented
    Observed base [(sitePC base 38, []), (sitePC base 39, [])] s after ∧
    after.pc = sitePC base 35 ∧ after.mem = s.mem ∧ after.status = s.status ∧
    after.readReg64 .x1 = s.readReg64 .x1 ∧ after.readReg64 .x2 = s.readReg64 .x2 ∧
    after.readReg64 .x3 = s.readReg64 .x3 - 1#64 := by
  let reduced := (s.writeReg64 .x3 (s.readReg64 .x3 - 1#64)).advancePC
  have effect : (program base).evalInst instructions[38]! s = reduced := subByte base s
  have next : reduced.pc = sitePC base 39 := by
    change s.pc + 4#64 = _
    rw [entry]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  have alive : reduced.status = .Running := live
  have preserved : ImageLoaded base reduced.mem := image
  have first := observe 38 image live entry
  have second := observe 39 preserved alive next
  rw [entry] at first
  rw [next] at second
  have trail : Observed base [(sitePC base 38, []), (sitePC base 39, [])] s
      ((program base).evalInst instructions[39]! reduced) := by
    change Observed base [(sitePC base 38, [])] s ((program base).evalInst instructions[38]! s)
      at first
    rw [effect] at first
    exact first.trans second
  dsimp only
  rw [effect]
  refine ⟨trail, ?_⟩
  have jump : (program base).evalInst instructions[39]! reduced =
      reduced.setPC (reduced.pc + (-16#64)) := rfl
  rw [jump, next]
  simp [reduced, State.readReg64, State.writeReg64, State.setPC, State.advancePC,
    RegFile.read, RegFile.write, sitePC, BitVec.add_assoc]
  rfl

theorem wordLoopIteration {base : Word} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = sitePC base 29)
    (more : 8 ≤ (s.readReg64 .x3).toNat)
    (canRead : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (canWrite : s.mem.canWrite (s.readReg64 .x2) 8 = true)
    (separate : Separated base (s.readReg64 .x2) 8) :
    ∃ final, Observed base
      [(sitePC base 29, []), (sitePC base 30, []),
       (sitePC base 31, [⟨s.readReg64 .x1, 8, false⟩]),
       (sitePC base 32, [⟨s.readReg64 .x2, 8, true⟩]),
       (sitePC base 33, []), (sitePC base 34, [])] s final ∧
      final.pc = sitePC base 29 ∧ final.status = .Running ∧ ImageLoaded base final.mem ∧
      final.mem = s.mem.write64 (s.readReg64 .x2) (s.mem.read64 (s.readReg64 .x1)) ∧
      final.readReg64 .x1 = s.readReg64 .x1 + 8#64 ∧
      final.readReg64 .x2 = s.readReg64 .x2 + 8#64 ∧
      final.readReg64 .x3 = s.readReg64 .x3 - 8#64 := by
  let entered := (program base).evalInst instructions[30]! ((program base).evalInst instructions[29]! s)
  obtain ⟨start, atLoad, regs, mem, status⟩ := wordLoopHead image live entry
  change entered.pc = _ at atLoad
  rw [if_neg (Nat.not_lt.mpr more)] at atLoad
  have source : entered.readReg64 .x1 = s.readReg64 .x1 := congrArg (·.read 1) regs
  have dest : entered.readReg64 .x2 = s.readReg64 .x2 := congrArg (·.read 2) regs
  have count : entered.readReg64 .x3 = s.readReg64 .x3 := congrArg (·.read 3) regs
  have ri : entered.mem.canRead (entered.readReg64 .x1) 8 = true := by rwa [source, mem]
  have wi : entered.mem.canWrite (entered.readReg64 .x2) 8 = true := by rwa [dest, mem]
  let stored := (program base).evalInst instructions[32]!
    ((program base).evalInst instructions[31]! entered)
  have copy := observeWord (mem ▸ image) (status.trans live) atLoad ri
  obtain ⟨written, advanced, still, movedSrc, movedDst, sameCount⟩ := copyWord base entered ri wi
  change stored.mem = _ at written
  rw [mem, source, dest] at written
  have resident : ImageLoaded base stored.mem := written ▸ retainImageWord _ image separate
  have atSub : stored.pc = sitePC base 33 := by
    change stored.pc = entered.pc + 8 at advanced
    rw [advanced, atLoad]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  obtain ⟨finish, returns, unchanged, running, srcFinal, dstFinal, left⟩ :=
    wordLoopTail resident (still.trans (status.trans live)) atSub
  rw [source, dest] at copy
  exact ⟨_, start.trans (copy.trans finish), returns, running.trans (still.trans (status.trans live)),
    unchanged ▸ resident, unchanged.trans written, srcFinal.trans (movedSrc.trans (congrArg (· + _) source)),
    dstFinal.trans (movedDst.trans (congrArg (· + _) dest)),
    left.trans (congrArg (· - _) (sameCount.trans count))⟩

theorem byteLoopIteration {base : Word} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = sitePC base 35)
    (more : s.readReg64 .x3 ≠ 0#64)
    (canRead : s.mem.canRead (s.readReg64 .x1) 1 = true)
    (canWrite : s.mem.canWrite (s.readReg64 .x2) 1 = true)
    (separate : Separated base (s.readReg64 .x2) 1) :
    ∃ final, Observed base
      [(sitePC base 35, []),
       (sitePC base 36, [⟨s.readReg64 .x1, 1, false⟩]),
       (sitePC base 37, [⟨s.readReg64 .x2, 1, true⟩]),
       (sitePC base 38, []), (sitePC base 39, [])] s final ∧
      final.pc = sitePC base 35 ∧ final.status = .Running ∧ ImageLoaded base final.mem ∧
      final.mem = s.mem.write8 (s.readReg64 .x2) (s.mem.read8 (s.readReg64 .x1)) ∧
      final.readReg64 .x1 = s.readReg64 .x1 + 1#64 ∧
      final.readReg64 .x2 = s.readReg64 .x2 + 1#64 ∧
      final.readReg64 .x3 = s.readReg64 .x3 - 1#64 := by
  let entered := (program base).evalInst instructions[35]! s
  obtain ⟨start, atLoad, regs, mem, status⟩ := byteLoopHead image live entry
  change entered.pc = _ at atLoad
  rw [if_neg more] at atLoad
  have source : entered.readReg64 .x1 = s.readReg64 .x1 := congrArg (·.read 1) regs
  have dest : entered.readReg64 .x2 = s.readReg64 .x2 := congrArg (·.read 2) regs
  have count : entered.readReg64 .x3 = s.readReg64 .x3 := congrArg (·.read 3) regs
  have ri : entered.mem.canRead (entered.readReg64 .x1) 1 = true := by rwa [source, mem]
  have wi : entered.mem.canWrite (entered.readReg64 .x2) 1 = true := by rwa [dest, mem]
  let stored := (program base).evalInst instructions[37]!
    ((program base).evalInst instructions[36]! entered)
  have copy := observeByte (mem ▸ image) (status.trans live) atLoad ri
  obtain ⟨written, advanced, still, movedSrc, movedDst, sameCount⟩ := copyByte base entered ri wi
  change stored.mem = _ at written
  rw [mem, source, dest] at written
  have resident : ImageLoaded base stored.mem := written ▸ retainImageByte _ image separate
  have atSub : stored.pc = sitePC base 38 := by
    change stored.pc = entered.pc + 8 at advanced
    rw [advanced, atLoad]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  obtain ⟨finish, returns, unchanged, running, srcFinal, dstFinal, left⟩ :=
    byteLoopTail resident (still.trans (status.trans live)) atSub
  rw [source, dest] at copy
  exact ⟨_, start.trans (copy.trans finish), returns, running.trans (still.trans (status.trans live)),
    unchanged ▸ resident, unchanged.trans written, srcFinal.trans (movedSrc.trans (congrArg (· + _) source)),
    dstFinal.trans (movedDst.trans (congrArg (· + _) dest)),
    left.trans (congrArg (· - _) (sameCount.trans count))⟩

end Libp2p.Copy.ARM64
