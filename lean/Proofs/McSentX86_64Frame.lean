import Proofs.McSentX86_64Path
import Requirements.McSentX86_64Equal

namespace Libp2p.McSent.X86_64
open X86
open Libp2p.PeerOther.X86_64 (load cmp branch zero)
open Libp2p.VarintLength.X86_64 (ambient)
set_option linter.unusedSimpArgs false

private theorem stepFrame (s : Cpu) (i : Nat) (g : GPR) (keep : g ∉ clobbered) :
    (stepEffect s i).regs.get g = s.regs.get g ∧
    ambient (stepEffect s i) = ambient s ∧
    (stepEffect s i).oracle.bits = s.oracle.bits := by
  unfold stepEffect
  split
  all_goals
    cases g <;> simp_all [clobbered, load, cmp, branch, zero, shiftRight, shiftLeft, mask,
      ambient, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Cpu.setRipChecked, Cpu.halt,
      Regs.set, Regs.get, Value.writeView]
  all_goals
    split <;> try simp_all [ambient]
  all_goals
    split <;> try simp_all [ambient]
  all_goals
    cases h : s.ms <;> simp_all [ambient]

theorem rollFrame (s : Cpu) (path : List Nat) (g : GPR) (keep : g ∉ clobbered) :
    (roll s path).regs.get g = s.regs.get g ∧ ambient (roll s path) = ambient s ∧
      (roll s path).oracle.bits = s.oracle.bits := by
  induction path generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons i tail ih =>
    obtain ⟨a, b, c⟩ := stepFrame s i g keep
    obtain ⟨r, u, o⟩ := ih (stepEffect s i)
    exact ⟨r.trans a, u.trans b, o.trans c⟩

end Libp2p.McSent.X86_64
