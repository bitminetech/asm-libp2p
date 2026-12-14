import Proofs.IdxAddX86_64Rounds
import Requirements.IdxAddX86_64Equal

namespace Libp2p.IdxAdd.X86_64
open X86
open Libp2p.ShellAddress.X86_64 (widened dword)
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

def initSites : List Nat := [0,1,2,3,4]

private theorem init {rights : Rights} {base : Val} {s : Cpu} {q : Request} {cells : Cells}
    (entry : Boundary rights base s q cells) :
    Located rights base s initSites ∧
    Partial base s q (roll s initSites) q.hash 0 64 ∧
    eventPath s initSites = setupTrace base s.regs.rsi := by
  refine ⟨?_, ?_, ?_⟩
  · simp [initSites, Located, permits, offsets, stepEffectWith, load, zero, Cpu.setReg, Cpu.setRip,
      Cpu.undefBit, Cpu.setFlags, Regs.set, entry.entry, entry.live, entry.codeImage, entry.readEntry,
      entry.readHash, entry.readSlots, BitVec.add_assoc]
    exact ⟨entry.readEntry, entry.readHash⟩
  · constructor <;> simp [initSites, roll, stepEffectWith, load, zero, Cpu.setReg, Cpu.setRip, Cpu.undefBit,
      Cpu.setFlags, Regs.set, Value.writeView, entry.entry, entry.live, entry.slots, entry.hash,
      entry.entryIndex, BitVec.add_assoc, dword]
    · exact entry.entryIndex
    · exact entry.hash
  · simp [initSites, eventPath, setupTrace, observationAt, plain, instructions, sites,
      stepEffectWith, load, zero, Cpu.setReg, Cpu.setRip, Cpu.undefBit, Cpu.setFlags, Regs.set,
      entry.entry, BitVec.add_assoc]

theorem setupRounds {rights : Rights} {base : Val} {s : Cpu} {q : Request} {cells : Cells}
    (entry : Boundary rights base s q cells) :
    Located rights base s (initSites ++ roundsSites 64) ∧
    (∃ y, Partial base s q (roll s (initSites ++ roundsSites 64)) y q.home 0) ∧
    eventPath s (initSites ++ roundsSites 64) = setupTrace base s.regs.rsi ++ roundsTrace base 64 := by
  obtain ⟨loc, first, trace⟩ := init entry
  obtain ⟨ok, last, observed⟩ := rounds entry first entry.valid.positive (by decide)
  rw [reduce_hash q.hash entry.valid.positive] at last
  rw [roll_append, eventPath_append, trace, observed]
  exact ⟨loc.append ok, last, rfl⟩

theorem entryValue {q : Request} {cells : Cells} (v : Valid q cells) :
    Value.trunc .d (Value.trunc .d (Value.trunc .d (BitVec.ofNat 64 q.entry) + 1#64)) =
      q.value.setWidth 64 := by
  have h := v.entryFits
  simp only [dword, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  apply congrArg (BitVec.setWidth 64)
  apply BitVec.eq_of_toNat_eq
  simp [Request.value, BitVec.toNat_setWidth]

end Libp2p.IdxAdd.X86_64
