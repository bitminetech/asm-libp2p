import Proofs.FanoutMaintainX86_64Restore
import Requirements.FanoutMaintainX86_64Execution

namespace Libp2p.FanoutMaintain.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


theorem scanUnique {k : Word} {q : Candidates.Request}
    (a : ScanRun rights c k q s t) (b : ScanRun rights c k q s u) : t = u :=
  Candidates.X86_64.unique a.entry a.ran b.ran

theorem drawUnique (a : DrawRun c s t) (b : DrawRun c s u) : t = u := a.ran.unique b.ran

theorem fillUnique {d f : Checkpoints} (a : Fill rights c d) (b : Fill rights c f)
    (enter : d.entered = f.entered) : d.ready = f.ready := by
  unfold Fill at a b
  by_cases empty : (retained c.a.q).length < goal c.a.q
  · rw [if_pos empty] at a b
    obtain ⟨choose,scan,setup,draw,start,loop,exit⟩ := a
    obtain ⟨choose',scan',setup',draw',start',loop',exit'⟩ := b
    rw [enter] at choose
    rw [segment_unique choose choose' rfl] at scan
    rw [scanUnique scan scan'] at setup
    rw [segment_unique setup setup' rfl] at draw
    rw [drawUnique draw draw'] at start
    rw [segment_unique start start' rfl] at loop
    rw [segment_unique loop loop' rfl] at exit
    exact segment_unique exit exit' rfl
  · rw [if_neg empty] at a b
    exact a.trans (enter.trans b.symm)

theorem filterUnique {d f : Checkpoints} (a : Filter rights c d) (b : Filter rights c f)
    (hit : d.tested = f.tested) : d.filtered = f.filtered := by
  unfold Filter at a b
  by_cases old : expired c.a.q
  · rw [if_pos old] at a b
    rw [hit] at a
    exact segment_unique a b rfl
  · rw [if_neg old] at a b
    obtain ⟨start,scan⟩ := a
    rw [hit] at start
    rw [segment_unique start b.1 rfl] at scan
    exact scanUnique scan b.2

theorem Execution.unique {d f : Checkpoints} (a : Execution rights c s d t) (b : Execution rights c s f u) :
    t = u := by
  obtain ⟨lead,filter,reset,fill,ret⟩ := a
  obtain ⟨lead',filter',reset',fill',ret'⟩ := b
  rw [filterUnique filter filter' (segment_unique lead lead' rfl)] at reset
  rw [fillUnique fill fill' (segment_unique reset reset' rfl)] at ret
  exact segment_unique ret ret' rfl

end Libp2p.FanoutMaintain.X86_64
