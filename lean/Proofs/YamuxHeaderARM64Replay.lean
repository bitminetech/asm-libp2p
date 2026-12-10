import Proofs.YamuxHeaderARM64Reference

namespace Libp2p.YamuxHeader.ARM64

open Arm64

inductive Retires (p : Program) : Nat → State → State → Prop where
  | zero (s : State) : Retires p 0 s s
  | snoc {n : Nat} {s t u : State} :
      Retires p n s t → Step p t u → Retires p (n + 1) s u

/-- Execute a prefix of the decoded straight-line instruction list. -/
def executePrefix (base : BitVec 64) (s : State) : Nat → State
  | 0 => s
  | n + 1 => (program base).evalInst (instructions[n]?.getD (.ret .lr)) (executePrefix base s n)

/-- A local invariant that must be established at each instruction before
using the prefix replay lemma. This is not an entry assumption or a baseline. -/
def PrefixReady (base : BitVec 64) (s : State) (n : Nat) : Prop :=
  ∀ k, k < n →
    (executePrefix base s k).status = .Running ∧
    HasImage base (executePrefix base s k).mem ∧
    (executePrefix base s k).pc = base + BitVec.ofNat 64 (4 * k)

theorem replayPrefix {base : BitVec 64} {s : State} {n : Nat}
    (bound : n ≤ words.length) (ready : PrefixReady base s n) :
    Retires (program base) n s (executePrefix base s n) := by
  induction n with
  | zero => exact .zero s
  | succ n ih =>
    have boundN : n < words.length := by omega
    have before : PrefixReady base s n := fun k hk => ready k (by omega)
    obtain ⟨running, loaded, pc⟩ := ready n (by omega)
    have fetched := fetch_instruction loaded ⟨n, boundN⟩
    have step : Step (program base) (executePrefix base s n)
        ((program base).evalInst (instructions[n]'(by exact boundN)) (executePrefix base s n)) := by
      apply Step.exec running
      simpa only [pc] using fetched
    have previous := ih (by omega) before
    have boundI : n < instructions.length := by simpa [words, instructions] using boundN
    apply Retires.snoc previous
    simpa [executePrefix, List.getElem?_eq_getElem boundI] using step

theorem executePrefix_complete (base : BitVec 64) (s : State) :
    executePrefix base s 14 = executeCall base s := by
  rfl

theorem loads_ready {base : BitVec 64} {s : State}
    (running : s.status = .Running) (loaded : HasImage base s.mem) (pc : s.pc = base)
    (r0 : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (r1 : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (r2 : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (r3 : s.mem.canRead (s.readReg64 .x3) 8 = true) :
    PrefixReady base s 5 := by
  intro k hk
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases cases with h | h | h | h | h <;> subst k
  all_goals simp_all [executePrefix, instructions, Program.evalInst, execInstWithSvc,
    execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    Memory.readSized, State.writeReg, State.writeReg64, State.advancePC, State.readReg64,
    RegFile.read, RegFile.write, BitVec.add_assoc]

/-- Replay through the first store from entry assumptions alone. -/
theorem replay_loads_and_first_store {base : BitVec 64} {s : State}
    (running : s.status = .Running) (loaded : HasImage base s.mem) (pc : s.pc = base)
    (r0 : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (r1 : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (r2 : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (r3 : s.mem.canRead (s.readReg64 .x3) 8 = true) :
    Retires (program base) 5 s (executePrefix base s 5) := by
  exact replayPrefix (by decide) (loads_ready running loaded pc r0 r1 r2 r3)

/-- A store outside the 56-byte code image leaves it available for fetch.
Adapted from asm-discv5@9ae6457308711f096d360a57705fbfb555f45f87. -/
theorem preserveImage {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ j, j < 56 → pointer ≠ base + BitVec.ofNat 64 j)
    (byte : BitVec 8) : HasImage base (m.write8 pointer byte) := by
  intro i
  obtain ⟨align, execute, word⟩ := loaded i
  let address := base + BitVec.ofNat 64 (4 * i.val)
  have apart' (j : Nat) (small : j < 4) : address + BitVec.ofNat 64 j ≠ pointer := by
    unfold address
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    symm
    apply apart
    have bound : i.val < 14 := i.isLt
    omega
  have cell (j : Nat) (small : j < 4) :
      (m.write8 pointer byte).cells (address + BitVec.ofNat 64 j) =
        m.cells (address + BitVec.ofNat 64 j) := by
    simp [Memory.write8, apart' j small]
  have p0 : (m.write8 pointer byte).cells address = m.cells address := by simpa using cell 0 (by decide)
  have p1 := cell 1 (by decide)
  have p2 := cell 2 (by decide)
  have p3 := cell 3 (by decide)
  change address.toNat % 4 = 0 ∧ (m.write8 pointer byte).canExec address 4 = true ∧
    (m.write8 pointer byte).read32 address = words[i.val]
  have execSame : (m.write8 pointer byte).canExec address 4 = m.canExec address 4 := by
    simp only [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc]
    simp only [show 1#64 + 1#64 = 2#64 by decide, show 1#64 + 2#64 = 3#64 by decide]
    rw [p0, p1, p2, p3]
  have wordSame : (m.write8 pointer byte).read32 address = m.read32 address := by
    simp only [Memory.read32, Memory.read8, BitVec.add_zero]
    rw [p0, p1, p2, p3]
  exact ⟨align, execSame.trans execute, wordSame.trans word⟩

theorem preserveImage_write16 {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ i, i < 2 → ∀ j, j < 56 →
      pointer + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (word : BitVec 16) : HasImage base (m.write16 pointer word) := by
  unfold Memory.write16
  apply preserveImage
  · apply preserveImage
    · exact loaded
    · simpa using apart 0 (by omega)
  · simpa using apart 1 (by omega)

theorem preserveImage_write32 {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ i, i < 4 → ∀ j, j < 56 →
      pointer + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (word : BitVec 32) : HasImage base (m.write32 pointer word) := by
  unfold Memory.write32
  apply preserveImage
  · apply preserveImage
    · apply preserveImage
      · apply preserveImage
        · exact loaded
        · simpa using apart 0 (by omega)
      · simpa using apart 1 (by omega)
    · simpa using apart 2 (by omega)
  · simpa using apart 3 (by omega)

theorem firstStore_ready {base : BitVec 64} {s : State}
    (running : s.status = .Running) (loaded : HasImage base s.mem) (pc : s.pc = base)
    (r0 : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (r1 : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (r2 : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (r3 : s.mem.canRead (s.readReg64 .x3) 8 = true)
    (h0 : s.mem.canWrite (s.readReg64 .x4) 1 = true)
    (apart : ∀ j, j < 56 → s.readReg64 .x4 ≠ base + BitVec.ofNat 64 j) :
    PrefixReady base s 6 := by
  intro k hk
  by_cases small : k < 5
  · exact loads_ready running loaded pc r0 r1 r2 r3 k small
  · have : k = 5 := by omega
    subst k
    have image := preserveImage loaded apart 0
    simp_all [executePrefix, instructions, Program.evalInst, execInstWithSvc,
      execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      Memory.readSized, Memory.writeSized, State.writeReg, State.writeReg64, State.setMem,
      State.advancePC, State.readReg64, RegFile.read, RegFile.write, BitVec.add_assoc]

theorem secondStore_ready {base : BitVec 64} {s : State}
    (running : s.status = .Running) (loaded : HasImage base s.mem) (pc : s.pc = base)
    (r0 : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (r1 : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (r2 : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (r3 : s.mem.canRead (s.readReg64 .x3) 8 = true)
    (h0 : s.mem.canWrite (s.readReg64 .x4) 1 = true)
    (h1 : s.mem.canWrite (s.readReg64 .x4 + 1) 1 = true)
    (apart0 : ∀ j, j < 56 → s.readReg64 .x4 ≠ base + BitVec.ofNat 64 j)
    (apart1 : ∀ j, j < 56 → s.readReg64 .x4 + 1 ≠ base + BitVec.ofNat 64 j) :
    PrefixReady base s 7 := by
  intro k hk
  by_cases small : k < 6
  · exact firstStore_ready running loaded pc r0 r1 r2 r3 h0 apart0 k small
  · have : k = 6 := by omega
    subst k
    have image := preserveImage (preserveImage loaded apart0 0) apart1
      ((s.mem.read64 (s.readReg64 .x0)).truncate 8)
    simp_all [executePrefix, instructions, Program.evalInst, execInstWithSvc,
      execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      Memory.readSized, Memory.writeSized, State.writeReg, State.writeReg64, State.setMem,
      State.advancePC, State.readReg64, RegFile.read, RegFile.write, BitVec.add_assoc,
      write8_canWrite]

theorem reverseFlags_ready {base : BitVec 64} {s : State}
    (running : s.status = .Running) (loaded : HasImage base s.mem) (pc : s.pc = base)
    (r0 : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (r1 : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (r2 : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (r3 : s.mem.canRead (s.readReg64 .x3) 8 = true)
    (h0 : s.mem.canWrite (s.readReg64 .x4) 1 = true)
    (h1 : s.mem.canWrite (s.readReg64 .x4 + 1) 1 = true)
    (apart0 : ∀ j, j < 56 → s.readReg64 .x4 ≠ base + BitVec.ofNat 64 j)
    (apart1 : ∀ j, j < 56 → s.readReg64 .x4 + 1 ≠ base + BitVec.ofNat 64 j) :
    PrefixReady base s 8 := by
  intro k hk
  by_cases small : k < 7
  · exact secondStore_ready running loaded pc r0 r1 r2 r3 h0 h1 apart0 apart1 k small
  · have : k = 7 := by omega
    subst k
    have image := preserveImage (preserveImage loaded apart0 0) apart1
      ((s.mem.read64 (s.readReg64 .x0)).truncate 8)
    simp_all [executePrefix, instructions, Program.evalInst, execInstWithSvc,
      execLdr, execStr, execDataProc1, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      Memory.readSized, Memory.writeSized, State.writeReg, State.writeReg64, State.setMem,
      State.advancePC, State.readReg, State.readReg32, State.readReg64, RegFile.read, RegFile.write, BitVec.add_assoc,
      write8_canWrite]

theorem flagsStore_ready {base : BitVec 64} {s : State}
    (running : s.status = .Running) (loaded : HasImage base s.mem) (pc : s.pc = base)
    (r0 : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (r1 : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (r2 : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (r3 : s.mem.canRead (s.readReg64 .x3) 8 = true)
    (h0 : s.mem.canWrite (s.readReg64 .x4) 1 = true)
    (h1 : s.mem.canWrite (s.readReg64 .x4 + 1) 1 = true)
    (h2 : s.mem.canWrite (s.readReg64 .x4 + 2) 2 = true)
    (apart2 : ∀ i, i < 2 → ∀ j, j < 56 → s.readReg64 .x4 + 2 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (apart0 : ∀ j, j < 56 → s.readReg64 .x4 ≠ base + BitVec.ofNat 64 j)
    (apart1 : ∀ j, j < 56 → s.readReg64 .x4 + 1 ≠ base + BitVec.ofNat 64 j) :
    PrefixReady base s 9 := by
  intro k hk
  by_cases small : k < 8
  · exact reverseFlags_ready running loaded pc r0 r1 r2 r3 h0 h1 apart0 apart1 k small
  · have : k = 8 := by omega
    subst k
    have image := preserveImage_write16 (preserveImage (preserveImage loaded apart0 0) apart1
      ((s.mem.read64 (s.readReg64 .x0)).truncate 8)) apart2
      ((((rev16_64 (((s.mem.read64 (s.readReg64 .x1)).truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64).truncate 16)
    simp_all [executePrefix, instructions, Program.evalInst, execInstWithSvc,
      execLdr, execStr, execDataProc1, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      Memory.readSized, Memory.writeSized, State.writeReg, State.writeReg64, State.setMem,
      State.advancePC, State.readReg, State.readReg32, State.readReg64, RegFile.read, RegFile.write, BitVec.add_assoc,
      write8_canWrite]

set_option maxHeartbeats 2000000 in
theorem reverseId_ready {base : BitVec 64} {s : State}
    (running : s.status = .Running) (loaded : HasImage base s.mem) (pc : s.pc = base)
    (r0 : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (r1 : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (r2 : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (r3 : s.mem.canRead (s.readReg64 .x3) 8 = true)
    (h0 : s.mem.canWrite (s.readReg64 .x4) 1 = true)
    (h1 : s.mem.canWrite (s.readReg64 .x4 + 1) 1 = true)
    (h2 : s.mem.canWrite (s.readReg64 .x4 + 2) 2 = true)
    (apart2 : ∀ i, i < 2 → ∀ j, j < 56 → s.readReg64 .x4 + 2 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (apart0 : ∀ j, j < 56 → s.readReg64 .x4 ≠ base + BitVec.ofNat 64 j)
    (apart1 : ∀ j, j < 56 → s.readReg64 .x4 + 1 ≠ base + BitVec.ofNat 64 j) :
    PrefixReady base s 10 := by
  intro k hk
  by_cases small : k < 9
  · exact flagsStore_ready running loaded pc r0 r1 r2 r3 h0 h1 h2 apart2 apart0 apart1 k small
  · have : k = 9 := by omega
    subst k
    have image := preserveImage_write16 (preserveImage (preserveImage loaded apart0 0) apart1
      ((s.mem.read64 (s.readReg64 .x0)).truncate 8)) apart2
      ((((rev16_64 (((s.mem.read64 (s.readReg64 .x1)).truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64).truncate 16)
    simp_all (config := { maxSteps := 1000000 }) [executePrefix, instructions, Program.evalInst, execInstWithSvc,
      execLdr, execStr, execDataProc1, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      Memory.readSized, Memory.writeSized, State.writeReg, State.writeReg64, State.setMem,
      State.advancePC, State.readReg, State.readReg32, State.readReg64, RegFile.read, RegFile.write, BitVec.add_assoc,
      write8_canWrite]

set_option maxHeartbeats 2000000 in
theorem idStore_ready {base : BitVec 64} {s : State}
    (running : s.status = .Running) (loaded : HasImage base s.mem) (pc : s.pc = base)
    (r0 : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (r1 : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (r2 : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (r3 : s.mem.canRead (s.readReg64 .x3) 8 = true)
    (h0 : s.mem.canWrite (s.readReg64 .x4) 1 = true)
    (h1 : s.mem.canWrite (s.readReg64 .x4 + 1) 1 = true)
    (h2 : s.mem.canWrite (s.readReg64 .x4 + 2) 2 = true)
    (h4 : s.mem.canWrite (s.readReg64 .x4 + 4) 4 = true)
    (apart4 : ∀ i, i < 4 → ∀ j, j < 56 → s.readReg64 .x4 + 4 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (apart2 : ∀ i, i < 2 → ∀ j, j < 56 → s.readReg64 .x4 + 2 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (apart0 : ∀ j, j < 56 → s.readReg64 .x4 ≠ base + BitVec.ofNat 64 j)
    (apart1 : ∀ j, j < 56 → s.readReg64 .x4 + 1 ≠ base + BitVec.ofNat 64 j) :
    PrefixReady base s 11 := by
  intro k hk
  by_cases small : k < 10
  · exact reverseId_ready running loaded pc r0 r1 r2 r3 h0 h1 h2 apart2 apart0 apart1 k small
  · have : k = 10 := by omega
    subst k
    have image := preserveImage_write32 (preserveImage_write16 (preserveImage (preserveImage loaded apart0 0) apart1
      ((s.mem.read64 (s.readReg64 .x0)).truncate 8)) apart2
      ((((rev16_64 (((s.mem.read64 (s.readReg64 .x1)).truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64).truncate 16)) apart4
      ((((rev32_64 (((s.mem.read64 (s.readReg64 .x2)).truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64).truncate 32)
    simp_all (config := { maxSteps := 1000000 }) [executePrefix, instructions, Program.evalInst, execInstWithSvc,
      execLdr, execStr, execDataProc1, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      Memory.readSized, Memory.writeSized, State.writeReg, State.writeReg64, State.setMem,
      State.advancePC, State.readReg, State.readReg32, State.readReg64, RegFile.read, RegFile.write, BitVec.add_assoc,
      write8_canWrite, write16_canWrite]

set_option maxHeartbeats 2000000 in
theorem reverseLength_ready {base : BitVec 64} {s : State}
    (running : s.status = .Running) (loaded : HasImage base s.mem) (pc : s.pc = base)
    (r0 : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (r1 : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (r2 : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (r3 : s.mem.canRead (s.readReg64 .x3) 8 = true)
    (h0 : s.mem.canWrite (s.readReg64 .x4) 1 = true)
    (h1 : s.mem.canWrite (s.readReg64 .x4 + 1) 1 = true)
    (h2 : s.mem.canWrite (s.readReg64 .x4 + 2) 2 = true)
    (h4 : s.mem.canWrite (s.readReg64 .x4 + 4) 4 = true)
    (apart4 : ∀ i, i < 4 → ∀ j, j < 56 → s.readReg64 .x4 + 4 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (apart2 : ∀ i, i < 2 → ∀ j, j < 56 → s.readReg64 .x4 + 2 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (apart0 : ∀ j, j < 56 → s.readReg64 .x4 ≠ base + BitVec.ofNat 64 j)
    (apart1 : ∀ j, j < 56 → s.readReg64 .x4 + 1 ≠ base + BitVec.ofNat 64 j) :
    PrefixReady base s 12 := by
  intro k hk
  by_cases small : k < 11
  · exact idStore_ready running loaded pc r0 r1 r2 r3 h0 h1 h2 h4 apart4 apart2 apart0 apart1 k small
  · have : k = 11 := by omega
    subst k
    have image := preserveImage_write32 (preserveImage_write16 (preserveImage (preserveImage loaded apart0 0) apart1
      ((s.mem.read64 (s.readReg64 .x0)).truncate 8)) apart2
      ((((rev16_64 (((s.mem.read64 (s.readReg64 .x1)).truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64).truncate 16)) apart4
      ((((rev32_64 (((s.mem.read64 (s.readReg64 .x2)).truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64).truncate 32)
    simp_all (config := { maxSteps := 1000000 }) [executePrefix, instructions, Program.evalInst, execInstWithSvc,
      execLdr, execStr, execDataProc1, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      Memory.readSized, Memory.writeSized, State.writeReg, State.writeReg64, State.setMem,
      State.advancePC, State.readReg, State.readReg32, State.readReg64, RegFile.read, RegFile.write, BitVec.add_assoc,
      write8_canWrite, write16_canWrite]

set_option maxHeartbeats 4000000 in
theorem lengthStore_ready {base : BitVec 64} {s : State}
    (running : s.status = .Running) (loaded : HasImage base s.mem) (pc : s.pc = base)
    (r0 : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (r1 : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (r2 : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (r3 : s.mem.canRead (s.readReg64 .x3) 8 = true)
    (h0 : s.mem.canWrite (s.readReg64 .x4) 1 = true)
    (h1 : s.mem.canWrite (s.readReg64 .x4 + 1) 1 = true)
    (h2 : s.mem.canWrite (s.readReg64 .x4 + 2) 2 = true)
    (h4 : s.mem.canWrite (s.readReg64 .x4 + 4) 4 = true)
    (h8 : s.mem.canWrite (s.readReg64 .x4 + 8) 4 = true)
    (apart8 : ∀ i, i < 4 → ∀ j, j < 56 → s.readReg64 .x4 + 8 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (apart4 : ∀ i, i < 4 → ∀ j, j < 56 → s.readReg64 .x4 + 4 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (apart2 : ∀ i, i < 2 → ∀ j, j < 56 → s.readReg64 .x4 + 2 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (apart0 : ∀ j, j < 56 → s.readReg64 .x4 ≠ base + BitVec.ofNat 64 j)
    (apart1 : ∀ j, j < 56 → s.readReg64 .x4 + 1 ≠ base + BitVec.ofNat 64 j) :
    PrefixReady base s 13 := by
  intro k hk
  by_cases small : k < 12
  · exact reverseLength_ready running loaded pc r0 r1 r2 r3 h0 h1 h2 h4 apart4 apart2 apart0 apart1 k small
  · have : k = 12 := by omega
    subst k
    have image := preserveImage_write32 (preserveImage_write32 (preserveImage_write16 (preserveImage (preserveImage loaded apart0 0) apart1
      ((s.mem.read64 (s.readReg64 .x0)).truncate 8)) apart2
      ((((rev16_64 (((s.mem.read64 (s.readReg64 .x1)).truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64).truncate 16)) apart4
      ((((rev32_64 (((s.mem.read64 (s.readReg64 .x2)).truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64).truncate 32)) apart8
      ((((rev32_64 (((s.mem.read64 (s.readReg64 .x3)).truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64).truncate 32)
    simp_all (config := { maxSteps := 1000000 }) [executePrefix, instructions, Program.evalInst, execInstWithSvc,
      execLdr, execStr, execDataProc1, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      Memory.readSized, Memory.writeSized, State.writeReg, State.writeReg64, State.setMem,
      State.advancePC, State.readReg, State.readReg32, State.readReg64, RegFile.read, RegFile.write, BitVec.add_assoc,
      write8_canWrite, write16_canWrite, write32_canWrite]

set_option maxHeartbeats 6000000 in
theorem status_ready {base : BitVec 64} {s : State}
    (running : s.status = .Running) (loaded : HasImage base s.mem) (pc : s.pc = base)
    (r0 : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (r1 : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (r2 : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (r3 : s.mem.canRead (s.readReg64 .x3) 8 = true)
    (h0 : s.mem.canWrite (s.readReg64 .x4) 1 = true)
    (h1 : s.mem.canWrite (s.readReg64 .x4 + 1) 1 = true)
    (h2 : s.mem.canWrite (s.readReg64 .x4 + 2) 2 = true)
    (h4 : s.mem.canWrite (s.readReg64 .x4 + 4) 4 = true)
    (h8 : s.mem.canWrite (s.readReg64 .x4 + 8) 4 = true)
    (apart8 : ∀ i, i < 4 → ∀ j, j < 56 → s.readReg64 .x4 + 8 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (apart4 : ∀ i, i < 4 → ∀ j, j < 56 → s.readReg64 .x4 + 4 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (apart2 : ∀ i, i < 2 → ∀ j, j < 56 → s.readReg64 .x4 + 2 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (apart0 : ∀ j, j < 56 → s.readReg64 .x4 ≠ base + BitVec.ofNat 64 j)
    (apart1 : ∀ j, j < 56 → s.readReg64 .x4 + 1 ≠ base + BitVec.ofNat 64 j) :
    PrefixReady base s 14 := by
  intro k hk
  by_cases small : k < 13
  · exact lengthStore_ready running loaded pc r0 r1 r2 r3 h0 h1 h2 h4 h8 apart8 apart4 apart2 apart0 apart1 k small
  · have : k = 13 := by omega
    subst k
    have prev := lengthStore_ready running loaded pc r0 r1 r2 r3 h0 h1 h2 h4 h8 apart8 apart4 apart2 apart0 apart1 12 (by omega)
    change ((program base).evalInst (.moveWide .W64 .MOVZ .x0 0 0) (executePrefix base s 12)).status = .Running ∧
      HasImage base ((program base).evalInst (.moveWide .W64 .MOVZ .x0 0 0) (executePrefix base s 12)).mem ∧
      ((program base).evalInst (.moveWide .W64 .MOVZ .x0 0 0) (executePrefix base s 12)).pc = base + BitVec.ofNat 64 (4 * 13)
    rw [eval_status]
    simp only [State.writeReg64, State.advancePC]
    obtain ⟨hrun, himage, hpc⟩ := prev
    exact ⟨hrun, himage, by rw [hpc]; simp [BitVec.add_assoc]⟩

/-- Fourteen fetched instructions retire under the declared code separation. -/
theorem executeCall_retires {base : BitVec 64} {s : State}
    (running : s.status = .Running) (loaded : HasImage base s.mem) (pc : s.pc = base)
    (r0 : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (r1 : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (r2 : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (r3 : s.mem.canRead (s.readReg64 .x3) 8 = true)
    (h0 : s.mem.canWrite (s.readReg64 .x4) 1 = true)
    (h1 : s.mem.canWrite (s.readReg64 .x4 + 1) 1 = true)
    (h2 : s.mem.canWrite (s.readReg64 .x4 + 2) 2 = true)
    (h4 : s.mem.canWrite (s.readReg64 .x4 + 4) 4 = true)
    (h8 : s.mem.canWrite (s.readReg64 .x4 + 8) 4 = true)
    (apart : ∀ i, i < 12 → ∀ j, j < 56 →
      s.readReg64 .x4 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j) :
    Retires (program base) 14 s (executeCall base s) := by
  have a0 : ∀ j, j < 56 → s.readReg64 .x4 ≠ base + BitVec.ofNat 64 j := by
    simpa using apart 0 (by omega)
  have a1 : ∀ j, j < 56 → s.readReg64 .x4 + 1 ≠ base + BitVec.ofNat 64 j := by
    simpa using apart 1 (by omega)
  have a2 : ∀ i, i < 2 → ∀ j, j < 56 → s.readReg64 .x4 + 2 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
    intro i hi j hj
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using apart (2 + i) (by omega) j hj
  have a4 : ∀ i, i < 4 → ∀ j, j < 56 → s.readReg64 .x4 + 4 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
    intro i hi j hj
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using apart (4 + i) (by omega) j hj
  have a8 : ∀ i, i < 4 → ∀ j, j < 56 → s.readReg64 .x4 + 8 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
    intro i hi j hj
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using apart (8 + i) (by omega) j hj
  rw [← executePrefix_complete]
  exact replayPrefix (by decide) (status_ready running loaded pc r0 r1 r2 r3 h0 h1 h2 h4 h8 a8 a4 a2 a0 a1)

/-- A disjoint contiguous write preserves every fetched instruction. -/
theorem preserveImage_writeBytes {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m) (bytes : List (BitVec 8))
    (apart : ∀ i, i < bytes.length → ∀ j, j < 56 →
      pointer + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j) :
    HasImage base (m.writeBytes pointer bytes) := by
  induction bytes generalizing m pointer with
  | nil => exact loaded
  | cons b rest ih =>
    have head : ∀ j, j < 56 → pointer ≠ base + BitVec.ofNat 64 j := by
      intro j hj
      simpa using apart 0 (by simp) j hj
    have tail : ∀ i, i < rest.length → ∀ j, j < 56 →
        pointer + 1 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
      intro i hi j hj
      rw [BitVec.add_assoc, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact apart (1 + i) (by simp; omega) j hj
    rw [Memory.writeBytes]
    exact ih (preserveImage loaded head b) tail

/-- A contiguous write preserves memory cells outside its byte addresses.
Adapted from asm-discv5@9ae6457308711f096d360a57705fbfb555f45f87. -/
theorem writeBytes_outside (m : Memory) (p a : BitVec 64) (bytes : List (BitVec 8))
    (outside : ∀ i, i < bytes.length → a ≠ p + BitVec.ofNat 64 i) :
    (m.writeBytes p bytes).cells a = m.cells a := by
  induction bytes generalizing m p with
  | nil => rfl
  | cons b rest ih =>
    have head : a ≠ p := by simpa using outside 0 (by simp)
    have tail (i : Nat) (valid : i < rest.length) : a ≠ p + 1 + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact outside (1 + i) (by simp; omega)
    rw [Memory.writeBytes, ih (m.write8 p b) (p + 1#64) tail]
    simp [Memory.write8, head]

theorem outputMemory_preserveImage {base : BitVec 64} (s : State)
    (loaded : HasImage base s.mem)
    (apart : ∀ i, i < 12 → ∀ j, j < 56 →
      s.readReg64 .x4 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j) :
    HasImage base (outputMemory s) := by
  rw [outputMemory_eq]
  apply preserveImage_writeBytes loaded
  simpa [expectedBytes] using apart

theorem outputMemory_outside (s : State) (a : BitVec 64)
    (outside : ∀ i, i < 12 → a ≠ s.readReg64 .x4 + BitVec.ofNat 64 i) :
    (outputMemory s).cells a = s.mem.cells a := by
  rw [outputMemory_eq]
  apply writeBytes_outside
  simpa [expectedBytes] using outside

end Libp2p.YamuxHeader.ARM64
