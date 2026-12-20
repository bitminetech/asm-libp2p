import Proofs.RpcSubRISCV64Complete
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}

variable {es : List Observation}

variable {l r : LeaveTrace} {i : Nat} {v : Machine} {q : Mapping}

theorem LeaveRun.unique (x : LeaveRun c p i s t l)
    (y : LeaveRun c p i s u r) : t = u := by
  obtain ⟨_,_,_,_,_,ok⟩ := MeshRemove.RISCV64.checked x.entry
  exact (ok.unique _ _ _ _ x.ran).2.2.2.trans (ok.unique _ _ _ _ y.ran).2.2.2.symm

theorem LeaveRun.traceEq (x : LeaveRun c p i s t l)
    (y : LeaveRun c q i u v r) : l = r := by
  obtain ⟨_,_,_,all⟩ := MeshRemove.RISCV64.verified (c.leave i)
  obtain ⟨_,left⟩ := all x.entry
  obtain ⟨_,right⟩ := all y.entry
  obtain ⟨a,b,d,_⟩ := left.unique _ _ _ _ x.ran
  obtain ⟨f,g,h,_⟩ := right.unique _ _ _ _ y.ran
  exact Prod.ext (a.trans f.symm) (Prod.ext (b.trans g.symm) (d.trans h.symm))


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

  | notify f =>
    change NotifyRun c p f s t at x
    change NotifyRun c p f s u at y
    obtain ⟨_,_,_,det⟩ := PeerTopic.RISCV64.equal.termination _ _ _ x.entry
    exact (det _ x.ran).trans (det _ y.ran).symm
  | remove i =>
    obtain ⟨_,h⟩ := x
    obtain ⟨_,j⟩ := y
    exact h.unique j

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
    (x : Execution c p s es a t) (y : Execution c p s fs b u) : t = u := Path.unique x y

end Libp2p.RpcSub.RISCV64
