import Models.YamuxHeaderARM64

namespace Libp2p.YamuxHeader.ARM64

open Arm64

theorem eval_load_type (base : BitVec 64) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false .x9 (.Offset .x0 0)) s =
      (s.writeReg64 .x9 (s.mem.read64 (s.readReg64 .x0))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg,
    evalAddrMode, readable, Memory.readSized, State.writeReg]

theorem eval_load_flags (base : BitVec 64) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x1) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false .x10 (.Offset .x1 0)) s =
      (s.writeReg64 .x10 (s.mem.read64 (s.readReg64 .x1))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, readable, Memory.readSized, State.writeReg]

theorem eval_load_id (base : BitVec 64) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x2) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false .x11 (.Offset .x2 0)) s =
      (s.writeReg64 .x11 (s.mem.read64 (s.readReg64 .x2))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, readable, Memory.readSized, State.writeReg]

theorem eval_load_length (base : BitVec 64) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x3) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false .x12 (.Offset .x3 0)) s =
      (s.writeReg64 .x12 (s.mem.read64 (s.readReg64 .x3))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, readable, Memory.readSized, State.writeReg]

theorem eval_store_zero (base : BitVec 64) (s : State)
    (writable : s.mem.canWrite (s.readReg64 .x4) 1 = true) :
    (program base).evalInst (.str .B8 .xzr (.Offset .x4 0)) s =
      (s.setMem (s.mem.write8 (s.readReg64 .x4) 0)).advancePC := by
  change s.mem.canWrite (s.regs.read 4#5) 1 = true at writable
  simp_all [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, Memory.writeSized, State.readReg64]

theorem eval_store_type (base : BitVec 64) (s : State)
    (writable : s.mem.canWrite (s.readReg64 .x4 + 1) 1 = true) :
    (program base).evalInst (.str .B8 .x9 (.Offset .x4 1)) s =
      (s.setMem (s.mem.write8 (s.readReg64 .x4 + 1) ((s.readReg64 .x9).truncate 8))).advancePC := by
  change s.mem.canWrite (s.regs.read 4#5 + 1) 1 = true at writable
  simp_all [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, Memory.writeSized, State.readReg64]

theorem eval_store_flags (base : BitVec 64) (s : State)
    (writable : s.mem.canWrite (s.readReg64 .x4 + 2) 2 = true) :
    (program base).evalInst (.str .H16 .x10 (.Offset .x4 2)) s =
      (s.setMem (s.mem.write16 (s.readReg64 .x4 + 2) ((s.readReg64 .x10).truncate 16))).advancePC := by
  change s.mem.canWrite (s.regs.read 4#5 + 2) 2 = true at writable
  simp_all [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, Memory.writeSized, State.readReg64]

theorem eval_store_id (base : BitVec 64) (s : State)
    (writable : s.mem.canWrite (s.readReg64 .x4 + 4) 4 = true) :
    (program base).evalInst (.str .W32 .x11 (.Offset .x4 4)) s =
      (s.setMem (s.mem.write32 (s.readReg64 .x4 + 4) ((s.readReg64 .x11).truncate 32))).advancePC := by
  change s.mem.canWrite (s.regs.read 4#5 + 4) 4 = true at writable
  simp_all [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, Memory.writeSized, State.readReg64]

theorem eval_store_length (base : BitVec 64) (s : State)
    (writable : s.mem.canWrite (s.readReg64 .x4 + 8) 4 = true) :
    (program base).evalInst (.str .W32 .x12 (.Offset .x4 8)) s =
      (s.setMem (s.mem.write32 (s.readReg64 .x4 + 8) ((s.readReg64 .x12).truncate 32))).advancePC := by
  change s.mem.canWrite (s.regs.read 4#5 + 8) 4 = true at writable
  simp_all [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, Memory.writeSized, State.readReg64]

theorem eval_reverse_flags (base : BitVec 64) (s : State) :
    (program base).evalInst (.dataProc1 .W32 .REV16 .x10 .x10) s =
      (s.writeReg .W32 .x10 (((rev16_64 (s.readReg .W32 .x10)).truncate 32).zeroExtend 64)).advancePC := rfl

theorem eval_reverse_id (base : BitVec 64) (s : State) :
    (program base).evalInst (.dataProc1 .W32 .REV .x11 .x11) s =
      (s.writeReg .W32 .x11 (((rev32_64 (s.readReg .W32 .x11)).truncate 32).zeroExtend 64)).advancePC := rfl

theorem eval_reverse_length (base : BitVec 64) (s : State) :
    (program base).evalInst (.dataProc1 .W32 .REV .x12 .x12) s =
      (s.writeReg .W32 .x12 (((rev32_64 (s.readReg .W32 .x12)).truncate 32).zeroExtend 64)).advancePC := rfl

theorem eval_status (base : BitVec 64) (s : State) :
    (program base).evalInst (.moveWide .W64 .MOVZ .x0 0 0) s =
      (s.writeReg64 .x0 0).advancePC := rfl

theorem eval_return (base : BitVec 64) (s : State) :
    (program base).evalInst (.ret .lr) s = s.setPC (s.readReg64 .lr) := rfl

/-- Byte stores do not change the model's normalized permissions. Adapted from
asm-discv5@9ae6457308711f096d360a57705fbfb555f45f87. -/
theorem write8_perm (m : Memory) (p a : BitVec 64) (b : BitVec 8) :
    (m.write8 p b).perm a = m.perm a := by
  by_cases eq : a = p
  · subst a
    simp only [Memory.perm, Memory.write8, Memory.rawPerm]
    cases m.cells p with
    | none => rfl
    | some cell =>
      obtain ⟨permission, byte⟩ := cell
      cases permission <;> rfl
  · simp [Memory.perm, Memory.rawPerm, Memory.write8, eq]

theorem write8_canWrite (m : Memory) (p a : BitVec 64) (b : BitVec 8) (n : Nat) :
    (m.write8 p b).canWrite a n = m.canWrite a n := by
  unfold Memory.canWrite
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.allPerm, write8_perm, ih]

theorem write16_canWrite (m : Memory) (p a : BitVec 64) (b : BitVec 16) (n : Nat) :
    (m.write16 p b).canWrite a n = m.canWrite a n := by
  simp [Memory.write16, write8_canWrite]

theorem write32_canWrite (m : Memory) (p a : BitVec 64) (b : BitVec 32) (n : Nat) :
    (m.write32 p b).canWrite a n = m.canWrite a n := by
  simp [Memory.write32, write8_canWrite]

theorem reverse16_low_bytes (word : BitVec 64) :
    (rev16_64 word).truncate 16 = word.extractLsb' 0 8 ++ word.extractLsb' 8 8 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i bound
  simp only [rev16_64, BitVec.getLsbD_append, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases first : i < 8
  · simp [first, bound]
  · simp [first, bound, show i - 8 < 8 by omega]
theorem reverse32_low_bytes (word : BitVec 64) :
    (rev32_64 word).truncate 32 = word.extractLsb' 0 8 ++ word.extractLsb' 8 8 ++
      word.extractLsb' 16 8 ++ word.extractLsb' 24 8 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i bound
  simp only [rev32_64, BitVec.getLsbD_append, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases a : i < 8
  · simp [a, bound]
  · by_cases b : i - 8 < 8
    · simp [a, b, bound]
    · by_cases c : i - 8 - 8 < 8
      · simp [a, b, c, bound]
      · simp [a, b, c, bound, show i - 8 - 8 - 8 < 8 by omega]
theorem store_reversed16 (memory : Memory) (address word : BitVec 64) :
    memory.write16 address ((rev16_64 word).truncate 16) =
      (memory.write8 address (word.extractLsb' 8 8)).write8 (address + 1) (word.extractLsb' 0 8) := by
  rw [reverse16_low_bytes]
  have b0 : (word.extractLsb' 0 8 ++ word.extractLsb' 8 8).extractLsb' 0 8 = word.extractLsb' 8 8 := by
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i bound
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [bound]
  have b1 : (word.extractLsb' 0 8 ++ word.extractLsb' 8 8).extractLsb' 8 8 = word.extractLsb' 0 8 := by
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i bound
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [bound, show ¬(8 + i < 8) by omega]
  simp [Memory.write16, b0, b1]
theorem store_reversed32 (memory : Memory) (address word : BitVec 64) :
    memory.write32 address ((rev32_64 word).truncate 32) =
      (((memory.write8 address (word.extractLsb' 24 8)).write8 (address + 1) (word.extractLsb' 16 8)).write8
        (address + 2) (word.extractLsb' 8 8)).write8 (address + 3) (word.extractLsb' 0 8) := by
  rw [reverse32_low_bytes]
  let packed := word.extractLsb' 0 8 ++ word.extractLsb' 8 8 ++ word.extractLsb' 16 8 ++ word.extractLsb' 24 8
  have b0 : packed.extractLsb' 0 8 = word.extractLsb' 24 8 := by
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i bound
    simp only [packed, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [bound]
  have b1 : packed.extractLsb' 8 8 = word.extractLsb' 16 8 := by
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i bound
    simp only [packed, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [bound, show ¬(8 + i < 8) by omega]
  have b2 : packed.extractLsb' 16 8 = word.extractLsb' 8 8 := by
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i bound
    simp only [packed, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [bound, show ¬(16 + i < 8) by omega, show ¬(16 + i - 8 < 8) by omega,
      show 16 + i - 8 - 8 = i by omega]
  have b3 : packed.extractLsb' 24 8 = word.extractLsb' 0 8 := by
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i bound
    simp only [packed, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [bound, show ¬(24 + i < 8) by omega, show ¬(24 + i - 8 < 8) by omega,
      show ¬(24 + i - 8 - 8 < 8) by omega, show 24 + i - 8 - 8 - 8 = i by omega]
  change memory.write32 address packed = _
  simp [Memory.write32, b0, b1, b2, b3]
def loadInputs (base : BitVec 64) (s : State) : State :=
  let p := program base
  let a := p.evalInst (.ldr .W64 .X64 false .x9 (.Offset .x0 0)) s
  let b := p.evalInst (.ldr .W64 .X64 false .x10 (.Offset .x1 0)) a
  let c := p.evalInst (.ldr .W64 .X64 false .x11 (.Offset .x2 0)) b
  p.evalInst (.ldr .W64 .X64 false .x12 (.Offset .x3 0)) c

theorem loadInputs_effect (base : BitVec 64) (s : State)
    (h0 : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (h1 : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (h2 : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (h3 : s.mem.canRead (s.readReg64 .x3) 8 = true) :
    let t := loadInputs base s
    t.readReg64 .x9 = s.mem.read64 (s.readReg64 .x0) ∧
    t.readReg64 .x10 = s.mem.read64 (s.readReg64 .x1) ∧
    t.readReg64 .x11 = s.mem.read64 (s.readReg64 .x2) ∧
    t.readReg64 .x12 = s.mem.read64 (s.readReg64 .x3) ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧
    t.readReg64 .x4 = s.readReg64 .x4 ∧ t.readReg64 .lr = s.readReg64 .lr := by
  change s.mem.canRead (s.regs.read 0#5) 8 = true at h0
  change s.mem.canRead (s.regs.read 1#5) 8 = true at h1
  change s.mem.canRead (s.regs.read 2#5) 8 = true at h2
  change s.mem.canRead (s.regs.read 3#5) 8 = true at h3
  simp_all [loadInputs, Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, State.writeReg,
    State.writeReg64, State.advancePC, State.readReg64, RegFile.read, RegFile.write]
def storeFields (base : BitVec 64) (s : State) : State :=
  let p := program base
  let a := p.evalInst (.str .B8 .xzr (.Offset .x4 0)) s
  let b := p.evalInst (.str .B8 .x9 (.Offset .x4 1)) a
  let c := p.evalInst (.dataProc1 .W32 .REV16 .x10 .x10) b
  let d := p.evalInst (.str .H16 .x10 (.Offset .x4 2)) c
  let e := p.evalInst (.dataProc1 .W32 .REV .x11 .x11) d
  let f := p.evalInst (.str .W32 .x11 (.Offset .x4 4)) e
  let g := p.evalInst (.dataProc1 .W32 .REV .x12 .x12) f
  let h := p.evalInst (.str .W32 .x12 (.Offset .x4 8)) g
  p.evalInst (.moveWide .W64 .MOVZ .x0 0 0) h

theorem storeFields_effect (base : BitVec 64) (s : State)
    (h0 : s.mem.canWrite (s.readReg64 .x4) 1 = true)
    (h1 : s.mem.canWrite (s.readReg64 .x4 + 1) 1 = true)
    (h2 : s.mem.canWrite (s.readReg64 .x4 + 2) 2 = true)
    (h4 : s.mem.canWrite (s.readReg64 .x4 + 4) 4 = true)
    (h8 : s.mem.canWrite (s.readReg64 .x4 + 8) 4 = true) :
    let t := storeFields base s
    t.readReg64 .x0 = 0 ∧ t.sp = s.sp ∧ t.status = s.status ∧
    t.readReg64 .lr = s.readReg64 .lr ∧
    t.mem = ((((s.mem.write8 (s.readReg64 .x4) 0).write8 (s.readReg64 .x4 + 1)
      ((s.readReg64 .x9).truncate 8)).write16 (s.readReg64 .x4 + 2)
      ((((rev16_64 (s.readReg .W32 .x10)).truncate 32).zeroExtend 64).truncate 16)).write32
      (s.readReg64 .x4 + 4) ((((rev32_64 (s.readReg .W32 .x11)).truncate 32).zeroExtend 64).truncate 32)).write32
      (s.readReg64 .x4 + 8) ((((rev32_64 (s.readReg .W32 .x12)).truncate 32).zeroExtend 64).truncate 32) := by
  change s.mem.canWrite (s.regs.read 4#5) 1 = true at h0
  change s.mem.canWrite (s.regs.read 4#5 + 1) 1 = true at h1
  change s.mem.canWrite (s.regs.read 4#5 + 2) 2 = true at h2
  change s.mem.canWrite (s.regs.read 4#5 + 4) 4 = true at h4
  change s.mem.canWrite (s.regs.read 4#5 + 8) 4 = true at h8
  simp_all [storeFields, Program.evalInst, execInstWithSvc, execStr, execDataProc1,
    execMoveWide, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, Memory.writeSized, State.writeReg, State.writeReg64, State.setMem,
    State.advancePC, State.readReg, State.readReg32, State.readReg64, RegFile.read, RegFile.write,
    write8_canWrite, write16_canWrite, write32_canWrite]
def executeCall (base : BitVec 64) (s : State) : State :=
  (program base).evalInst (.ret .lr) (storeFields base (loadInputs base s))

def outputMemory (s : State) : Memory :=
  let out := s.readReg64 .x4
  let typ := s.mem.read64 (s.readReg64 .x0)
  let flags := s.mem.read64 (s.readReg64 .x1)
  let ident := s.mem.read64 (s.readReg64 .x2)
  let length := s.mem.read64 (s.readReg64 .x3)
  let flagBytes : BitVec 16 := (((rev16_64 ((flags.truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64).truncate 16
  let idBytes : BitVec 32 := (((rev32_64 ((ident.truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64).truncate 32
  let lengthBytes : BitVec 32 := (((rev32_64 ((length.truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64).truncate 32
  let m0 := s.mem.write8 out 0
  let m1 := m0.write8 (out + 1) (typ.truncate 8)
  let m2 := m1.write16 (out + 2) flagBytes
  let m3 := m2.write32 (out + 4) idBytes
  m3.write32 (out + 8) lengthBytes

theorem executeCall_effect (base : BitVec 64) (s : State)
    (r0 : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (r1 : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (r2 : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (r3 : s.mem.canRead (s.readReg64 .x3) 8 = true)
    (h0 : s.mem.canWrite (s.readReg64 .x4) 1 = true)
    (h1 : s.mem.canWrite (s.readReg64 .x4 + 1) 1 = true)
    (h2 : s.mem.canWrite (s.readReg64 .x4 + 2) 2 = true)
    (h4 : s.mem.canWrite (s.readReg64 .x4 + 4) 4 = true)
    (h8 : s.mem.canWrite (s.readReg64 .x4 + 8) 4 = true) :
    let t := executeCall base s
    t.readReg64 .x0 = 0 ∧ t.pc = s.readReg64 .lr ∧
    t.sp = s.sp ∧ t.status = s.status ∧ t.mem = outputMemory s := by
  let pre := loadInputs base s
  obtain ⟨v0, v1, v2, v3, hm, hsp, hstatus, hp, hlr⟩ := loadInputs_effect base s r0 r1 r2 r3
  have w0 : pre.mem.canWrite (pre.readReg64 .x4) 1 = true := by simpa [pre, hm, hp] using h0
  have w1 : pre.mem.canWrite (pre.readReg64 .x4 + 1) 1 = true := by simpa [pre, hm, hp] using h1
  have w2 : pre.mem.canWrite (pre.readReg64 .x4 + 2) 2 = true := by simpa [pre, hm, hp] using h2
  have w4 : pre.mem.canWrite (pre.readReg64 .x4 + 4) 4 = true := by simpa [pre, hm, hp] using h4
  have w8 : pre.mem.canWrite (pre.readReg64 .x4 + 8) 4 = true := by simpa [pre, hm, hp] using h8
  obtain ⟨zero, sp, status, lr, memory⟩ := storeFields_effect base pre w0 w1 w2 w4 w8
  change ((program base).evalInst (.ret .lr) (storeFields base pre)).readReg64 .x0 = 0 ∧ _
  rw [eval_return]
  simp only [State.setPC]
  refine ⟨zero, lr.trans hlr, sp.trans hsp, status.trans hstatus, ?_⟩
  change (storeFields base pre).mem = outputMemory s
  change pre.readReg64 .x9 = _ at v0
  change pre.readReg64 .x10 = _ at v1
  change pre.readReg64 .x11 = _ at v2
  change pre.readReg64 .x12 = _ at v3
  change pre.mem = s.mem at hm
  change pre.readReg64 .x4 = s.readReg64 .x4 at hp
  simpa [outputMemory, State.readReg, State.readReg32, hm, hp, v0, v1, v2, v3] using memory
theorem reverse16_clean (word : BitVec 64) :
    (((rev16_64 ((word.truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64).truncate 16 =
      (rev16_64 word).truncate 16 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i bound
  simp only [rev16_64, BitVec.getLsbD_append, BitVec.truncate, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases h : i < 8
  · simp [h, bound, show i < 32 by omega, show 8+i < 32 by omega, show i < 64 by omega, show 8+i < 64 by omega]
  · simp [h, bound, show i < 32 by omega, show i - 8 < 8 by omega, show i < 64 by omega, show i-8 < 64 by omega, show i-8 < 32 by omega]
theorem reverse32_clean (word : BitVec 64) :
    (((rev32_64 ((word.truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64).truncate 32 =
      (rev32_64 word).truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i bound
  simp only [rev32_64, BitVec.getLsbD_append, BitVec.truncate, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases a : i < 8
  · simp [a, bound, show 24+i < 32 by omega, show i < 64 by omega, show 24+i < 64 by omega]
  · by_cases b : i - 8 < 8
    · simp [a, b, bound, show 16+(i-8) < 32 by omega, show i < 64 by omega, show 16+(i-8) < 64 by omega]
    · by_cases c : i - 8 - 8 < 8
      · simp [a, b, c, bound, show 8+(i-8-8) < 32 by omega, show i < 64 by omega, show 8+(i-8-8) < 64 by omega]
      · simp [a, b, c, bound, show i - 8 - 8 - 8 < 8 by omega, show i < 64 by omega, show i-8-8-8 < 64 by omega, show i-8-8-8 < 32 by omega]
def expectedBytes (s : State) : List (BitVec 8) :=
  let typ := s.mem.read64 (s.readReg64 .x0)
  let flags := s.mem.read64 (s.readReg64 .x1)
  let ident := s.mem.read64 (s.readReg64 .x2)
  let length := s.mem.read64 (s.readReg64 .x3)
  [0, typ.truncate 8, flags.extractLsb' 8 8, flags.extractLsb' 0 8,
   ident.extractLsb' 24 8, ident.extractLsb' 16 8, ident.extractLsb' 8 8, ident.extractLsb' 0 8,
   length.extractLsb' 24 8, length.extractLsb' 16 8, length.extractLsb' 8 8, length.extractLsb' 0 8]

theorem extract_clean (word : BitVec 64) (offset : Nat) (bound : offset ≤ 24) :
    ((word.truncate 32).zeroExtend 64).extractLsb' offset 8 = word.extractLsb' offset 8 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
  simp [hi, show offset + i < 32 by omega, show offset + i < 64 by omega]

theorem outputMemory_eq (s : State) :
    outputMemory s = s.mem.writeBytes (s.readReg64 .x4) (expectedBytes s) := by
  simp [outputMemory, expectedBytes, store_reversed16, store_reversed32, extract_clean, Memory.writeBytes, BitVec.add_assoc]
end Libp2p.YamuxHeader.ARM64
