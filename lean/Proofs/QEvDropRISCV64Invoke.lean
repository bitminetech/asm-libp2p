import Proofs.QEvDropRISCV64CopyBoundary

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

theorem copyInputInside (r : Region) (member : r ∈ c.copyInputs)
    {a : Address} (inside : r.Contains a) : c.frame.Contains a ∨ c.state.Contains a := by
  simp only [Call.copyInputs, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · left
    rw [show c.slot 0 = c.frameBase by simp [Call.slot]] at inside
    exact ⟨inside.1, Nat.lt_of_lt_of_le inside.2 (Nat.add_le_add_left (by decide : 48 ≤ 80) _)⟩
  · exact False.elim ((Nat.not_lt_of_ge inside.1) inside.2)
  · exact .inr inside

theorem copySafe {a : Address}
    (safe : PeerSafe c p a) :
    Copy.RISCV64.PeerSafe p (callee c.base) c.copyInputs c.state a := by
  refine ⟨safe.1, fun b inside => (safe.2 c.leafText (by simp [Call.regions]) b inside),
    ?_, fun b inside => (safe.2 c.state (by simp [Call.regions]) b inside)⟩
  intro r member b inside
  rcases copyInputInside r member inside with frame | buf
  · exact (safe.2 c.frame (by simp [Call.regions]) b frame)
  · exact (safe.2 c.state (by simp [Call.regions]) b buf)


theorem liftCopy {ks : List Copy.RISCV64.Index} {es : List Copy.RISCV64.Event}
    (run : Copy.RISCV64.ClosedRun p (callee c.base) (resume c.base) c.copyInputs c.state ks es t u) :
    ClosedRun c p t (es.map Sum.inr) u := by
  induction run with
  | stop => exact .done _
  | @step k ks event es a b d edge _ ih =>
    refine .next ?_ ih
    intro writes safe
    obtain ⟨actual, observation⟩ := edge.2 writes (fun w mem => copySafe (safe w mem))
    rw [← observation]
    exact .copy k actual

theorem invoke (e : Entry c p s) (h : Ready c p s t) :
    ∃ u events, ClosedRun c p t (events.map Sum.inr) u ∧ middleTrace c events ∧
      u.regs.get? .PC = some (resume c.base) ∧ Copy.RISCV64.Frame p c.state t u ∧
      u.regs.get? .x10 = some 0 ∧
      Copy.RISCV64.memoryView p u = (Copy.runJob (Copy.RISCV64.memoryView p t)
        (copyJob c.records c.accepted) (c.slot 48).toNat c.events.toNat).2 := by
  have pc : t.regs.get? .PC = some (Copy.RISCV64.sitePC (callee c.base) 0) := by
    change t.regs.get? .PC = some (callee c.base + 0#64)
    rw [BitVec.add_zero, h.pc]
  have code : Copy.RISCV64.InvocationCode p (callee c.base) t := ⟨e.leafValid,h.loaded.leaf,e.leafEven⟩
  have aligned := frame_aligned e.stackAligned e.stackFits
  have context : Copy.Layout (copyJob c.records c.accepted) (c.slot 48).toNat c.events.toNat :=
    ⟨stack_slot c 48 (by decide) aligned, e.stateAligned, (c.slot 48).isLt, by
      change c.events.toNat + (partOffset + capacity) < 2^64
      rw [← Nat.add_assoc]
      exact e.stateFits, .inr (.inr rfl)⟩
  have fits : (c.slot 0).toNat + 48 ≤ 2^64 := by
    rw [show c.slot 0 = c.frameBase by simp [Call.slot]]
    have : c.frameBase.toNat + 80 ≤ 2^64 := e.frameValid
    omega
  have call := Copy.RISCV64.invoke_reference (p := p) (s := t) (base := callee c.base)
    (arg := c.slot 0) (src := c.slot 48) (dst := c.events) (target := resume c.base)
    (inputs := c.copyInputs)
  rw [readJob h, serialized e.valid] at call
  obtain ⟨u, first, walk, frame, status, mem⟩ := call (e.leafGrants t h.stable) code pc
    h.descriptor h.source h.dest context (by simp [Call.copyInputs]) fits
    (stack_slot c 0 (by decide) aligned) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    e.isolatedState h.link (evenSite e 30) (outsideResume e)
  obtain ⟨events, closed, obs, data⟩ := walk.close first.returned (outsideResume e)
  have pcs := obs.pcs
  rw [Copy.RISCV64.callTrace, planned e.valid] at pcs
  rw [Copy.RISCV64.callAccess, planned e.valid] at data
  refine ⟨u,events,liftCopy closed,⟨pcs,data⟩,first.returned,frame,?_,mem⟩
  rw [Copy.runJob, resolve_copy _ _ _ _ e.valid] at status
  change (u.regs.get? .x10).map BitVec.toNat = some 0 at status
  cases eq : u.regs.get? .x10 with
  | none => rw [eq] at status; contradiction
  | some v =>
    rw [eq, Option.map_some] at status
    exact congrArg some (BitVec.eq_of_toNat_eq (Option.some.inj status))

end Libp2p.QEvDrop.RISCV64
