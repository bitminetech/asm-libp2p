import Proofs.CopyX86_64Guards

namespace Libp2p.Copy.X86_64

open X86

def roomRejected (extent offset count : Val) : Bool :=
  comparison .b extent offset || comparison .b (extent - offset) count

theorem roomRejected_exact (extent offset count : Val) :
    roomRejected extent offset count = !machineRoom offset count extent := by
  simp only [roomRejected, comparison, Cc.eval, machineRoom]
  by_cases h : extent.toNat < offset.toNat
  · simp [h, show ¬ offset.toNat ≤ extent.toNat by omega, ← Nat.not_le]
  · simp [h, show offset.toNat ≤ extent.toNat by omega, ← Nat.not_le]

def overlapRejected (destination source count : Val) : Bool :=
  !comparison .be destination source && comparison .b (destination - source) count

theorem overlapRejected_exact (destination source count : Val) :
    overlapRejected destination source count = !machineForwardSafe source destination count := by
  simp only [overlapRejected, comparison, Cc.eval, machineForwardSafe]
  by_cases h : destination.toNat < source.toNat
  · simp [h, show destination.toNat ≤ source.toNat by omega]
  · by_cases same : destination = source
    · subst destination
      simp
    · have different : (destination == source) = false := by simpa using same
      have strict : source.toNat < destination.toNat := by
        have unequal : destination.toNat ≠ source.toNat := fun eq => same (BitVec.eq_of_toNat_eq eq)
        omega
      simp [h, different, show ¬ destination.toNat ≤ source.toNat by omega, ← Nat.not_le]

theorem formAddresses {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = sitePC base 30) :
    ∃ t, Run base [30, 31] s t ∧ t.rip = sitePC base 32 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs.rsi = s.regs.rsi + s.regs.r9 ∧
      t.regs.rdx = s.regs.rdx + s.regs.r11 ∧ t.regs.r10 = s.regs.r10 := by
  obtain ⟨first, atNext, aLive, aMem, aRegs⟩ :=
    registerStep (next := 31) .formSource (by rfl) image live pc
  obtain ⟨second, atEnd, tLive, tMem, tRegs⟩ :=
    registerStep (next := 32) .formDestination (by rfl) (aMem ▸ image) aLive atNext
  refine ⟨_, first.trans second, atEnd, tLive, tMem.trans aMem, ?_⟩
  rw [tRegs, aRegs]
  exact ⟨rfl, rfl, rfl⟩

end Libp2p.Copy.X86_64
