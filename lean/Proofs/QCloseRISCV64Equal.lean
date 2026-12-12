import Proofs.QCloseRISCV64Properties

namespace Libp2p.QClose.RISCV64

open Discv5.Baseline
open QEvent.RISCV64 (applyPeerWrites_regs)

theorem equal : Equal requirements := by
  constructor
  · intro _ _ _ entry
    obtain ⟨final, run, _, _, _, _, status, memory⟩ := invoke entry
    exact ⟨final, run.serial, status, memory⟩
  · intro _ _ _ entry
    obtain ⟨final, run, stable, pc, sp, ra, _, _⟩ := invoke entry
    exact ⟨final, run.serial, pc, sp, ra, stable.registers⟩
  · intro _ _ _ entry
    obtain ⟨final, run, stable, _, _, _, _, memory⟩ := invoke entry
    refine ⟨final, run.serial, memory, stable.ordinary, fun _ mem _ _ _ data => trace_owned entry mem data, ?_⟩
    intro address away
    rw [memory]
    exact result_frame entry address away
  · intro _ _ _ entry
    obtain ⟨final, run, _, pc, _, _, _, _⟩ := invoke entry
    exact ⟨final, run.serial, pc, fun _ => trace_away entry run.serial, fun _ alt =>
      run_deterministic entry alt run.serial⟩
  · intro _ _ _ entry slots len safe
    obtain ⟨final, run, _, pc, _, _, status, memory⟩ := invoke entry
    exact ⟨final, run.serial, memory, run.schedule slots len safe,
      by simpa only [applyPeerWrites_regs] using pc,
      by simpa only [applyPeerWrites_regs] using status⟩
  · intro _ _ _ _ _ _ first second same
    obtain ⟨a, left, _, _, _, _, _, _⟩ := invoke first
    obtain ⟨b, right, _, _, _, _, _, _⟩ := invoke second
    exact ⟨a, b, left.serial, right.serial, public_trace same⟩
  · intro _ _ _ entry
    obtain ⟨final, run, stable, _, _, _, status, memory⟩ := invoke entry
    exact ⟨final, run.serial, memory, status, stable.registers⟩
  · refine ⟨by decide +kernel, by decide +kernel, ?_⟩
    intro c _ _ entry
    obtain ⟨final, run, _, _, _, _, _, _⟩ := invoke entry
    refine ⟨final, run.serial, ?_⟩
    have fits : c.offer.request.enough ↔ c.request.fits := reservation_fits _ entry.layout
    by_cases h : c.request.fits <;>
      simp [trace, prefixTrace, suffixTrace, QEvent.RISCV64.trace, QEvent.RISCV64.path,
        fits, h]
  · intro _ _ _ entry
    obtain ⟨final, run, stable, _, _, _, _, _⟩ := invoke entry
    exact ⟨final, run.serial, stable.tags, stable.effects, stable.cycles, stable.choices⟩

#print axioms equal

end Libp2p.QClose.RISCV64
