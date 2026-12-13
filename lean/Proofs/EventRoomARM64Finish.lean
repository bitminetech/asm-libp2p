import Proofs.EventRoomARM64Path
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.EventRoom.ARM64

open Arm64
open VarintLength.ARM64 (ambient read64_after_write64)
set_option linter.unusedSimpArgs false

private theorem write_loaded {base ptr : BitVec 64} {m : Memory} (v : BitVec 64)
    (loaded : HasImage base m)
    (disjoint : ∀ (i : Fin 37) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠ ptr + BitVec.ofNat 64 k.val) :
    HasImage base (m.write64 ptr v) := by
  intro i
  obtain ⟨aligned, executable, word⟩ := loaded i
  have cell (j : Fin 4) := Libp2p.VarintLength.ARM64.write64_outside m ptr
    (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) v (disjoint i j)
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change (m.write64 ptr v).cells (base + BitVec.ofNat 64 (4 * i.val) + 0#64) = _ at h0
  change (m.write64 ptr v).cells (base + BitVec.ofNat 64 (4 * i.val) + 1#64) = _ at h1
  change (m.write64 ptr v).cells (base + BitVec.ofNat 64 (4 * i.val) + 2#64) = _ at h2
  change (m.write64 ptr v).cells (base + BitVec.ofNat 64 (4 * i.val) + 3#64) = _ at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨aligned,
    by simpa [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc, h0, h1, h2, h3] using executable,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using word⟩

def exitState (s t : State) : State :=
  ((t.setMem (referenceMemory s)).writeReg64 .x0 0).setPC (s.readReg64 .lr)

theorem finish {base : Addr} {s t : State} (entry : Entry base s)
    (snap : Snapshot s t) (pc : t.pc = sitePC base 34)
    (address : t.readReg64 .lr = s.readReg64 .lr)
    (room : t.readReg64 (.gpr 6#5) = result s) :
    Retires (program base) [evt base s 34, evt base s 35, evt base s 36] t (exitState s t) := by
  let a35 := (t.setMem (referenceMemory s)).setPC (sitePC base 35)
  let a36 := (a35.writeReg64 .x0 0).setPC (sitePC base 36)
  have live := snap.running.trans entry.running
  have memory : HasImage base (referenceMemory s) := by
    apply write_loaded (result s) entry.loaded
    intro i j k equal
    exact entry.codeSeparate k ⟨4*i.val+j.val, by have := i.isLt; omega⟩
      (by simpa only [BitVec.ofNat_add, BitVec.add_assoc] using equal.symm)
  have store : Retires (program base) [evt base s 34] t a35 := by
    have writable : t.mem.canWrite (t.readReg64 x2) 8 = true := by
      rw [snap.output, snap.mem]
      exact entry.outputWritable
    apply atSite 34 (snap.mem ▸ entry.loaded) live pc
    · change t.mem.canWrite (t.readReg64 x2 + 0#64) 8 = true
      simpa only [BitVec.add_zero] using writable
    · change (t.pc, some (t.readReg64 x2 + 0#64, 8)) = _
      rw [BitVec.add_zero, pc, snap.output]
      rfl
    · change (program base).evalInst (.str .X64 (.gpr 6#5) (.Offset x2 0#64)) t = a35
      change (ShellSize.ARM64.program base).evalInst (.str .X64 (.gpr 6#5) (.Offset x2 0#64)) t = a35
      rw [ShellSize.ARM64.store base t (.gpr 6#5) x2 (by decide) writable]
      change (t.setMem (t.mem.write64 (t.readReg64 x2) (t.readReg64 (.gpr 6#5)))).setPC (t.pc + 4#64) = _
      rw [snap.output, snap.mem, room, pc, pc_add base 34 1]
      rfl
    · exact .done _
  have status : Retires (program base) [evt base s 35] a35 a36 := by
    apply atSite 35 (s := a35) memory live (rfl : a35.pc = sitePC base 35)
    · trivial
    · rfl
    · change (a35.writeReg64 .x0 0).setPC (sitePC base 35 + 4#64) = _
      rw [pc_add base 35 1]
    · exact .done _
  have ret : Retires (program base) [evt base s 36] a36 (exitState s t) := by
    apply atSite 36 (s := a36) memory live (rfl : a36.pc = sitePC base 36)
    · trivial
    · rfl
    · change a36.setPC (a36.readReg64 .lr) = _
      have lr : a36.readReg64 .lr = s.readReg64 .lr := by
        simpa [a36, a35, State.setPC, State.setMem, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
          using address
      rw [lr]
    · exact .done _
  exact store.append (status.append ret)

end Libp2p.EventRoom.ARM64
