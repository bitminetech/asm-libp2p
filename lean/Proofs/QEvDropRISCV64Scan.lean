import Proofs.QEvDropRISCV64Body

noncomputable section

namespace Libp2p.QEvDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open QEvent.RISCV64 (Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (region_contains_offset patchWord applyPeerWrites)
open MplexHeader.RISCV64 (physicalApart)

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Placement} {s t u : Machine} {i j : Fin 33}

theorem scan (e : Entry c p s) {cursor n : Nat} (rs : Events)
    (h : LoopAt c p s t 6 cursor n) (fit : n < 2^64) (aligned : cursor % 8 = 0)
    (total : cursor + byteCount rs = byteCount c.records)
    (headers : scanHeaders (p.view s) c cursor rs)
    (widths : ∀ r ∈ rs, 16 ≤ r.length ∧ r.length % 8 = 0) :
    ∃ u left, ClosedRun c p t ((scanTrace c cursor rs n).map Sum.inl) u ∧
      LoopAt c p s u 13 (cursor + removed rs n) left := by
  induction rs generalizing t cursor n with
  | nil =>
    obtain ⟨a, test⟩ := countBranch e h fit
    cases n with
    | zero =>
      rw [if_pos rfl] at test
      exact ⟨a, 0, register_chain test.edge (.done _), h.flow test⟩
    | succ n =>
      rw [if_neg (Nat.succ_ne_zero n)] at test
      have same : cursor = byteCount c.records := total
      obtain ⟨d,limit⟩ := sizeBranch e (h.flow test) (Nat.le_of_eq same)
      rw [if_pos (Nat.le_of_eq same.symm)] at limit
      exact ⟨d,n+1,register_chain test.edge (register_chain limit.edge (.done _)), (h.flow test).flow limit⟩
  | cons r rs ih =>
    obtain ⟨a, test⟩ := countBranch e h fit
    cases n with
    | zero =>
      rw [if_pos rfl] at test
      exact ⟨a,0,register_chain test.edge (.done _),h.flow test⟩
    | succ n =>
      rw [if_neg (Nat.succ_ne_zero n)] at test
      obtain ⟨len,multiple⟩ := widths r (by simp)
      rw [byteCount] at total
      have bound := e.valid.1
      obtain ⟨d,limit⟩ := sizeBranch e (h.flow test) (by omega)
      rw [if_neg (by omega : ¬byteCount c.records ≤ cursor)] at limit
      rw [scanHeaders] at headers
      obtain ⟨b, bodyRun, loop⟩ := scanBody e ((h.flow test).flow limit) aligned (by omega) headers.1
      obtain ⟨u,left,tail,exit⟩ := ih loop (by omega) (by omega) (by omega) headers.2
        (fun rec' member => widths rec' (by simp [member]))
      refine ⟨u,left,?_,?_⟩
      · rw [scanTrace, List.map_append]
        exact (register_chain test.edge (register_chain limit.edge bodyRun)).append tail
      · rw [removed, List.take_succ_cons, byteCount, ← Nat.add_assoc]
        exact exit

theorem scanned (e : Entry c p s) :
    ∃ t left, ClosedRun c p s (((setupTrace c).map Sum.inl) ++
      (scanTrace c 0 c.records c.accepted).map Sum.inl) t ∧
        LoopAt c p s t 13 (removed c.records c.accepted) left := by
  obtain ⟨a, start, h⟩ := setup e
  obtain ⟨v,left,walk,last⟩ := scan e c.records h e.acceptedFits rfl (Nat.zero_add _) e.headers e.valid.2
  rw [Nat.zero_add] at last
  exact ⟨v,left,start.append walk,last⟩

end Libp2p.QEvDrop.RISCV64
