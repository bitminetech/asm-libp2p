import Proofs.RpcPartialRISCV64Complete
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}

variable {es : List Observation}


theorem Piece.unique {k : Stage} {fs : List Observation}
    (x : Piece c p es s t k) (y : Piece c p fs s u k) : t = u := by
  cases k with
  | code => exact segment_unique x y rfl
  | parsePacket => exact Decoding.unique x y
  | digest f =>
    change DigestRun c p (topic c.a.q f) s t at x
    change DigestRun c p (topic c.a.q f) s u at y
    obtain ⟨_,_,_,det⟩ := Hash.RISCV64.equal.termination _ _ _ x.entry
    exact (det _ _ x.ran).1.trans (det _ _ y.ran).1.symm
  | find f =>
    change FindRun c p f s t at x
    change FindRun c p f s u at y
    obtain ⟨_,_,_,det,_⟩ := TopicFind.RISCV64.equal.termination _ _ _ _ _ _ _ _ x.entry
    exact (det _ _ x.ran).1.trans (det _ _ y.ran).1.symm
  | reserve f =>
    change ActionRun c p f s t at x
    change ActionRun c p f s u at y
    obtain ⟨_,_,_,det,_⟩ := ActionReserve.RISCV64.equal.termination _ _ _ _ _ _ _ x.entry
    exact (det _ _ x.ran).1.trans (det _ _ y.ran).1.symm

theorem Path.unique {ks : List Stage} {a b : Report} {fs : List Observation}
    (x : Path c p es s ks a t) (y : Path c p fs s ks b u) : t = u := by
  induction x generalizing b u with
  | done => cases y;rfl
  | next p _ ih =>
    cases y with
    | next q rest =>
      cases p.unique q
      exact ih rest

theorem Execution.unique {a b : Report} {fs : List Observation}
    (x : Execution c p s es a t) (y : Execution c p s fs b u) : t = u := Path.unique x.1 y.1

end Libp2p.RpcPartial.RISCV64
