import Proofs.QResetRISCV64Properties

noncomputable section
namespace Libp2p.QReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
variable [placement : Placement]

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

private theorem public_trace {c d : Call}
    (base : c.base = d.base) (events : c.events = d.events) (input : c.input = d.input)
    (stack : c.stack = d.stack) (header : c.request.header = d.request.header) :
    trace c = trace d := by
  have sameRequest : reservation c.request = reservation d.request := by simp [reservation, header]
  have sameOffer : c.offer = d.offer := by
    simp [Call.offer, Call.frameBase, Call.slot, sameRequest, base, events, stack]
  have fits : c.request.fits = d.request.fits := by simp [Input.fits, header]
  have wrapper : wrapperEvent c = wrapperEvent d := by
    funext i
    simp [wrapperEvent, base, Call.slot, Call.queue, Call.frameBase, sameRequest, events, input, stack]
  simp only [trace, prefixTrace, suffixTrace, sameOffer, fits, wrapper]

theorem equal : Equal requirements := by
  constructor
  · intro c p s e
    obtain ⟨t, run, _, _, _, _, status, memory⟩ := execute_reset e
    exact ⟨t, run.serial, status, memory⟩
  · intro c p s e
    obtain ⟨t, run, stable, pc, sp, ra, _, _⟩ := execute_reset e
    exact ⟨t, run.serial, pc, sp, ra, stable.registers⟩
  · intro c p s e
    obtain ⟨t, run, stable, _, _, _, _, memory⟩ := execute_reset e
    exact ⟨t, run.serial, memory, stable.ordinary,
      fun ev present w a n reaches i within => trace_access e present w a n reaches i within,
      fun a away => memory ▸ frame_memory e a away⟩
  · intro c p s e
    obtain ⟨t, run, _, pc, _⟩ := execute_reset e
    refine ⟨t, run.serial, pc, ?_, fun u other => unique e other run.serial⟩
    intro ev inside eq
    rcases trace_pc e inside with here | there
    · exact e.returnAway.1 (eq ▸ here)
    · exact e.returnAway.2 (eq ▸ there)
  · intro c p s e slots length safe
    obtain ⟨t, run, _, _, _, _, _, memory⟩ := execute_reset e
    exact ⟨t, run.serial, memory, run.schedule slots length safe⟩
  · intro c d p q s t e f base events input stack header
    obtain ⟨u, one, _⟩ := execute_reset e
    obtain ⟨v, two, _⟩ := execute_reset f
    exact ⟨u, v, one.serial, two.serial, public_trace base events input stack header⟩
  · intro c p s e
    obtain ⟨t, run, stable, _, _, _, status, memory⟩ := execute_reset e
    exact ⟨t, run.serial, status, memory, stable.effects, stable.tags⟩
  · refine ⟨rfl, by decide +kernel, ?_⟩
    intro c p s e
    obtain ⟨t, run, _⟩ := execute_reset e
    exact ⟨t, run.serial, trace_length e⟩
  · intro c p s e
    obtain ⟨t, run, stable, _⟩ := execute_reset e
    exact ⟨t, run.serial, stable.effects, stable.tags, stable.cycles, stable.choices⟩

#print axioms equal

end Libp2p.QReset.RISCV64
