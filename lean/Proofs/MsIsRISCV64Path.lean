import Proofs.MsIsRISCV64Access

namespace Libp2p.MsIs.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord address_offset region_contains_offset applyPeerWrites)
open ByteComparison.RISCV64 (jobAddress stackRegion linkSlot writeRegions readJob publicTrace)
set_option maxRecDepth 7000
set_option maxHeartbeats 3500000

variable {c : Call} {p : Placement} {s t u : Machine}

inductive Path (c : Call) (p : Placement) : List Event → Machine → Machine → Prop where
  | done {s : Machine} (pc : s.regs.get? .PC = some c.returnPC) : Path c p [] s s
  | step {s t u : Machine} {i : Fin 24} {tail : List Event}
      (one : ClosedStep c p i s t) (rest : Path c p tail t u) : Path c p (.inl i :: tail) s u
  | nested {s t u : Machine} {events : List Copy.RISCV64.Event} {tail : List Event}
      (run : ByteComparison.RISCV64.Certified p (callee c.base) c.job c.left c.right c.out c.job
        (resume c.base) (compareInputs c) events s t)
      (bounds : ByteComparison.RISCV64.ObservationsWithin (callee c.base) c.job c.job c.out
        (compareInputs c) events)
      (rest : Path c p tail t u) : Path c p (events.map Sum.inr ++ tail) s u

variable {evs : List Event} {start : Machine}

theorem notReturn (e : Entry c p start) (i : Fin 24) : sitePC c.base i ≠ c.returnPC := by
  intro h
  have inside := ownSpan e i 0 (by decide)
  rw [BitVec.add_zero,h] at inside
  exact e.returnAway c.text (by simp [Call.code]) inside

theorem Path.serial (e : Entry c p start) (path : Path c p evs s t) : Run c p evs s t := by
  induction path with
  | done h => exact .done h
  | step one _ ih =>
    exact .step (notReturn e _) (one.2 [] (by simp)) one.1 ih
  | nested run _ _ ih => exact .nested run.observed ih

theorem Path.grants (e : Entry c p start) (path : Path c p evs s t) : ∀ ev ∈ evs, Granted c ev := by
  induction path with
  | done _ => simp
  | step _ _ ih =>
    intro ev h
    rcases List.mem_cons.mp h with rfl|mem
    · exact ownGranted e _
    · exact ih ev mem
  | nested _ bound _ ih =>
    intro ev h
    rcases List.mem_append.mp h with first|later
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp first
      exact childGranted e bound v hv
    · exact ih ev later

open QEvent.RISCV64 (applyPeerWrites_append applyPeerWrites_regs)

theorem Path.schedule (e : Entry c p start) (path : Path c p evs s t)
    (prior : List Peer) (gs : List (List Peer)) (len : gs.length = evs.length + 1)
    (before : ∀ w ∈ prior, PeerSafe c p w.1) (safe : ∀ w ∈ gs.flatten, PeerSafe c p w.1) :
    Scheduled c p gs evs (applyPeerWrites s prior) (applyPeerWrites t (prior ++ gs.flatten)) := by
  induction path generalizing prior gs with
  | done h =>
    cases gs with
    | nil => simp at len
    | cons g rest =>
      have nil : rest = [] := List.length_eq_zero_iff.mp (by simpa using len)
      subst rest
      simp only [List.flatten_cons,List.flatten_nil,List.append_nil,applyPeerWrites_append]
      exact .done g (by rw [applyPeerWrites_regs,applyPeerWrites_regs]; exact h)
  | @step s t u i tail one _ ih =>
    cases gs with
    | nil => simp at len
    | cons g rest =>
      have joined : ∀ w ∈ prior ++ g, PeerSafe c p w.1 := by
        intro w hw
        exact (List.mem_append.mp hw).elim (before w) (fun h => safe w (List.mem_append_left _ h))
      have next := one.2 (prior ++ g) joined
      have seen := (observed_peers c i s (prior ++ g)).trans one.1
      rw [applyPeerWrites_append s] at next seen
      have sub := ih (prior ++ g) rest (by simpa using len) joined
        (fun w h => safe w (List.mem_append_right _ h))
      rw [List.append_assoc] at sub
      exact .step (notReturn e i) next seen sub
  | @nested s t u events tail call _ _ ih =>
    let child := gs.take events.length
    let rest := gs.drop events.length
    have splitGs : child ++ rest = gs := List.take_append_drop _ _
    have flat : gs.flatten = child.flatten ++ rest.flatten := by
      rw [← splitGs,List.flatten_append]
    rw [flat] at safe
    simp only [List.length_append,List.length_map] at len
    have cLen : child.length = events.length := by
      rw [show child = gs.take events.length from rfl,List.length_take,Nat.min_eq_left (by omega)]
    have nextLen : rest.length = tail.length + 1 := by
      unfold rest
      rw [List.length_drop]
      omega
    have cSafe : ∀ w ∈ child.flatten, PeerSafe c p w.1 := fun w h => safe w (List.mem_append_left _ h)
    have native := call.schedule prior (child ++ [[]]) (by simp [cLen]) (childSafe e before)
      (childSafe e (by simpa using cSafe))
    simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil] at native
    have joined : ∀ w ∈ prior ++ child.flatten, PeerSafe c p w.1 :=
      fun w h => (List.mem_append.mp h).elim (before w) (cSafe w)
    have next := ih _ rest nextLen joined (fun w h => safe w (List.mem_append_right _ h))
    have res := Scheduled.nested native next
    rw [splitGs,List.append_assoc,← flat] at res
    exact res

end Libp2p.MsIs.RISCV64
