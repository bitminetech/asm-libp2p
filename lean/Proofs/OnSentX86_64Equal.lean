import Proofs.OnSentX86_64Finish
import Proofs.OnSentX86_64Public
import Proofs.OnSentX86_64Footprint
import Proofs.OnSentX86_64Schedule

namespace Libp2p.OnSent.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)



set_option maxRecDepth 12000
set_option maxHeartbeats 900000

open VarintLength.X86_64 (ambient)

theorem preserves {s t : Cpu} (same : kept t = kept s) :
    (∀ r : GPR, Preserved r → t.regs.get r = s.regs.get r) ∧
      t.oracle.bits = s.oracle.bits ∧ ambient t = ambient s := by
  simp only [kept, Prod.mk.injEq] at same
  obtain ⟨bx, bp, di, a, b, c, d, f, bits, env⟩ := same
  refine ⟨?_, bits, env⟩
  intro r keep
  cases r <;> simp [Preserved, Conn.X86_64.Preserved] at keep <;> assumption

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s extent g e
    obtain ⟨t, r⟩ := serial e
    exact ⟨t, r.run, r.value, r.mem⟩
  · intro base s extent g e
    obtain ⟨t, r⟩ := serial e
    exact ⟨t, r.run, r.pc, r.stack, r.ms, (preserves r.saved).1⟩
  · intro base s extent g e
    obtain ⟨t, r⟩ := serial e
    refine ⟨t, r.run, ?_, fun _ member _ _ _ hit => footprint e member hit⟩
    rw [r.mem]
    exact outside base s g
  · intro base s extent g e
    obtain ⟨t, r⟩ := serial e
    exact ⟨t, r.run, r.pc, noEarly e r.run, fun _ other => unique e other r.run⟩
  · intro base s extent g e slots size code allowed
    obtain ⟨t, r⟩ := serial e
    have run : Retires base (fullTrace base s g) s t := r.run
    exact ⟨t, r.run, r.mem, run.schedule slots size
      (fun w mem => ⟨(code w mem).2, allowed w mem⟩)⟩
  · intro base s t extent g es et pub
    obtain ⟨u, r⟩ := serial es
    obtain ⟨v, q⟩ := serial et
    exact ⟨u, v, r.run, q.run, publicTrace es et pub⟩
  · intro base s extent g e
    obtain ⟨t, r⟩ := serial e
    exact ⟨t, r.run, r.value, r.mem, (preserves r.saved).2.2⟩
  · refine ⟨rfl, Conn.X86_64.equal.timing.1, Slot.X86_64.equal.timing.1, ?_⟩
    intro base s extent g e
    obtain ⟨t, r⟩ := serial e
    refine ⟨t, r.run, ?_⟩
    cases h : reference (request s g) (wordsAt s) <;>
      simp [fullTrace, returnTrace, setupTrace, h] <;> omega
  · intro base s extent g e
    obtain ⟨t, r⟩ := serial e
    exact ⟨t, r.run, (preserves r.saved).2⟩

end Libp2p.OnSent.X86_64
