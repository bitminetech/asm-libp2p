import Proofs.YamuxHeaderARM64Replay

namespace Libp2p.YamuxHeader.ARM64

open Arm64

/-- Fetched ARM64 execution refines the pinned EthLib word adapter. This is
an invocation theorem; section 8's complete baseline and artifact binding
are separate obligations. -/
theorem invocation_refines {base : BitVec 64} {s : State}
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
    ∃ t, Retires (program base) 14 s t ∧
      t.readReg64 .x0 = 0 ∧ t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status ∧
      t.mem = s.mem.writeBytes (s.readReg64 .x4)
        ((fromWords (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0)))
          (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x1)))
          (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x2)))
          (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x3)))).map UInt8.toBitVec) := by
  exact ⟨executeCall base s, executeCall_retires running loaded pc r0 r1 r2 r3 h0 h1 h2 h4 h8 apart,
    executeCall_refines base s r0 r1 r2 r3 h0 h1 h2 h4 h8⟩

/-- The decoded call leaves every byte outside its output unchanged. -/
theorem executeCall_memory_frame (base : BitVec 64) (s : State) (a : BitVec 64)
    (r0 : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (r1 : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (r2 : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (r3 : s.mem.canRead (s.readReg64 .x3) 8 = true)
    (h0 : s.mem.canWrite (s.readReg64 .x4) 1 = true)
    (h1 : s.mem.canWrite (s.readReg64 .x4 + 1) 1 = true)
    (h2 : s.mem.canWrite (s.readReg64 .x4 + 2) 2 = true)
    (h4 : s.mem.canWrite (s.readReg64 .x4 + 4) 4 = true)
    (h8 : s.mem.canWrite (s.readReg64 .x4 + 8) 4 = true)
    (outside : ∀ i, i < 12 → a ≠ s.readReg64 .x4 + BitVec.ofNat 64 i) :
    (executeCall base s).mem.cells a = s.mem.cells a := by
  obtain ⟨_, _, _, _, memory⟩ := executeCall_effect base s r0 r1 r2 r3 h0 h1 h2 h4 h8
  rw [memory]
  exact outputMemory_outside s a outside

/-- Output writes retain all memory permissions. -/
theorem writeBytes_perm (m : Memory) (p a : BitVec 64) (bytes : List (BitVec 8)) :
    (m.writeBytes p bytes).perm a = m.perm a := by
  induction bytes generalizing m p with
  | nil => rfl
  | cons b rest ih =>
    rw [Memory.writeBytes, ih]
    exact write8_perm m p a b

theorem executeCall_permissions (base : BitVec 64) (s : State) (a : BitVec 64)
    (r0 : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (r1 : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (r2 : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (r3 : s.mem.canRead (s.readReg64 .x3) 8 = true)
    (h0 : s.mem.canWrite (s.readReg64 .x4) 1 = true)
    (h1 : s.mem.canWrite (s.readReg64 .x4 + 1) 1 = true)
    (h2 : s.mem.canWrite (s.readReg64 .x4 + 2) 2 = true)
    (h4 : s.mem.canWrite (s.readReg64 .x4 + 4) 4 = true)
    (h8 : s.mem.canWrite (s.readReg64 .x4 + 8) 4 = true) :
    (executeCall base s).mem.perm a = s.mem.perm a := by
  obtain ⟨_, _, _, _, memory⟩ := executeCall_effect base s r0 r1 r2 r3 h0 h1 h2 h4 h8
  rw [memory, outputMemory_eq]
  exact writeBytes_perm _ _ _ _

end Libp2p.YamuxHeader.ARM64
