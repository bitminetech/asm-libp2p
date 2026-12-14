import Requirements.QAckedARM64
import Proofs.QStreamOfARM64

namespace Libp2p.QAcked.ARM64

open Arm64
open MplexHeader (Span)

variable [placement : Placement]

theorem Retires.append {base : Val} {startTrace suffix : List Access} {s t u : State}
    (first : Retires base startTrace s t) (second : Retires base suffix t u) :
    Retires base (startTrace ++ suffix) s u := by
  induction first with
  | done => exact second
  | next step _ ih => exact .next step (ih second)

theorem caller_step {base : Val} {s : State} (i : Fin 32)
    (running : s.status = .Running) (pc : s.pc = site base i)
    (image : HasImage base s.mem) (grant : granted s instructions[i.val]!) :
    Step base s ((program base).evalInst instructions[i.val]! s) (observed s instructions[i.val]!) :=
  .caller i running pc (pc ▸ fetch image i) grant

private theorem lift_leaf {base : Val} {trace : List QStreamOf.ARM64.Access} {s t : State}
    (run : QStreamOf.ARM64.Retires (QStreamOf.ARM64.program (leaf base)) trace s t)
    (inside : ∀ event ∈ trace, Span (leaf base) 92 event.1) :
    Retires base (trace.map leafAccess) s t := by
  induction run with
  | done => exact .done _
  | next step _ ih =>
    exact .next (.callee (inside _ (by simp)) step) (ih fun e h => inside e (by simp [h]))

omit placement in
private theorem path_bound (q : QStreamOf.Lookup) (i : Nat) (member : i ∈ QStreamOf.ARM64.path q) :
    i < 23 := by
  unfold QStreamOf.ARM64.path at member
  split at member
  · split at member
    · split at member
      · split at member <;> simp at member <;> omega
      · simp at member; omega
    · simp at member; omega
  · simp at member; omega

/-- Reuse the actual checked QStreamOf proof at the relocated target;
each callee step remains part of the caller trace. -/
theorem lookup_execution {base : Val} {s : State} (q : QStreamOf.Lookup)
    (entry : QStreamOf.ARM64.Entry (leaf base) s q) :
    ∃ t, Retires base ((QStreamOf.ARM64.callTrace (leaf base) s q).map leafAccess) s t ∧
      QStreamOf.ARM64.Exit s t (BitVec.ofNat 64 q.result) := by
  obtain ⟨t, run, post⟩ := QStreamOf.ARM64.executes (leaf base) s q entry
  refine ⟨t, lift_leaf run ?_, post⟩
  intro event member
  obtain ⟨i, seen, rfl⟩ := List.mem_map.mp member
  exact ⟨4 * i, by have := path_bound q i seen; omega, rfl⟩

end Libp2p.QAcked.ARM64
