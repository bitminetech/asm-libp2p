import Proofs.RpcMsgRISCV64Unique
import Requirements.RpcMsgRISCV64Pairs
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}

variable {es : List Observation}


theorem pieceTrace {k : Stage} {v : Machine}
    (h : Piece c p es s t k) (j : Piece c p es u v k) :
    Pair c p es (s,t) (u,v) k := by
  cases k with
  | code | parsePacket => exact ⟨h,j⟩
  | penalty i =>
    obtain ⟨l,x⟩ := h
    obtain ⟨r,y⟩ := j
    cases x.traceEq y
    exact ⟨_,x,y⟩
  | digest | find | alloc => exact ⟨h,j⟩

theorem pathTrace {ks : List Stage} {a b : Report} {v : Machine}
    (h : Path c p es s ks a t) (j : Path c p es u ks b v) :
    Pairs c p es ks a b := by
  induction h generalizing u b with
  | done => cases j;trivial
  | next one _ ih =>
    cases j with
    | next two rest => exact ⟨pieceTrace one two,ih rest⟩

theorem publicTrace : PublicTraceClaim := by
  intro c p s t e d
  obtain ⟨es,run⟩ := complete c p e.1.geometry
  obtain ⟨xs,u,a,_⟩ := run e
  obtain ⟨ys,v,b,_⟩ := run d
  exact ⟨es,xs,ys,u,v,a,b,pathTrace a b⟩

theorem verified (e : Entry c p s) :
    ∃ es tr u, Execution c p s es tr u ∧ Good c p s u := by
  obtain ⟨es,run⟩ := complete c p e.1.geometry
  exact ⟨es,run e⟩

end Libp2p.RpcMsg.RISCV64
