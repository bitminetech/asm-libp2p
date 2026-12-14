import Proofs.GossipInReadyRISCV64FrameSteps

noncomputable section
namespace Libp2p.GossipInReady.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites address_offset region_contains_offset)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {c : Call} {p : Mapping} {s t u v : Machine}


theorem loadAt6 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 6))
    (ptr : t.regs.get? .x2 = some (c.frameBase))
    (value : mappedBytes (p.view t) (c.slot 1) 8 = c.request.state) :
    ∃ u, ClosedStep c p t u (wrapperEvent c 6) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 7) ∧
      u.mem = t.mem ∧ u.regs.get? .x10 = some (c.request.state) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → u.regs.get? r = t.regs.get? r := by
  have known := read2 (prepare c.base 6 t) _ ((prepareRead (by decide)).trans ptr)
  have obs : observed c.base (siteAt 6) t = wrapperEvent c 6 := by
    change (⟨_, _, (t.regs.get? .x2).map (fun x => _)⟩ : Observation) = _
    rw [ptr]
    rfl
  have h := e.closedLoad stable loaded 6 pc (.Regidx 2) (.Regidx 10) .x10 (fun v => v) 8
    (c.frameBase) (c.slot 1) rfl known (.inl (slotSafe c 1)) (rfl) (slotAligned e 1) (fun _ => rfl) (by decide) rfl
  dsimp only at h
  rw [obs, value] at h
  exact ⟨_,h.1,h.2.1,h.2.2,advancePc c.base 6 7 t .x10 _ rfl,rfl,
    advanceKnown _ _ _ _ _ (by decide),fun _ h k d => advanceRegOther _ _ _ _ _ h k d⟩

theorem loadAt7 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 7))
    (ptr : t.regs.get? .x2 = some (c.frameBase))
    (value : mappedBytes (p.view t) (c.slot 2) 8 = c.request.query) :
    ∃ u, ClosedStep c p t u (wrapperEvent c 7) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 8) ∧
      u.mem = t.mem ∧ u.regs.get? .x11 = some (c.request.query) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x11 → u.regs.get? r = t.regs.get? r := by
  have known := read2 (prepare c.base 7 t) _ ((prepareRead (by decide)).trans ptr)
  have obs : observed c.base (siteAt 7) t = wrapperEvent c 7 := by
    change (⟨_, _, (t.regs.get? .x2).map (fun x => _)⟩ : Observation) = _
    rw [ptr]
    rfl
  have h := e.closedLoad stable loaded 7 pc (.Regidx 2) (.Regidx 11) .x11 (fun v => v) 16
    (c.frameBase) (c.slot 2) rfl known (.inl (slotSafe c 2)) (rfl) (slotAligned e 2) (fun _ => rfl) (by decide) rfl
  dsimp only at h
  rw [obs, value] at h
  exact ⟨_,h.1,h.2.1,h.2.2,advancePc c.base 7 8 t .x11 _ rfl,rfl,
    advanceKnown _ _ _ _ _ (by decide),fun _ h k d => advanceRegOther _ _ _ _ _ h k d⟩

theorem loadAt8 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 8))
    (ptr : t.regs.get? .x11 = some (c.request.query))
    (value : mappedBytes (p.view t) (c.request.query) 8 = c.request.streamOffset) :
    ∃ u, ClosedStep c p t u (wrapperEvent c 8) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 9) ∧
      u.mem = t.mem ∧ u.regs.get? .x5 = some (c.request.streamOffset) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → u.regs.get? r = t.regs.get? r := by
  have known := read11 (prepare c.base 8 t) _ ((prepareRead (by decide)).trans ptr)
  have obs : observed c.base (siteAt 8) t = wrapperEvent c 8 := by
    change (⟨_, _, (t.regs.get? .x11).map (fun x => _)⟩ : Observation) = _
    rw [ptr]
    have h : c.request.query + 0#64 = c.request.query := BitVec.add_zero _
    change (⟨_, _, some (false, c.request.query + 0#64, 8)⟩ : Observation) = _
    rw [h]; rfl
  have h := e.closedLoad stable loaded 8 pc (.Regidx 11) (.Regidx 5) .x5 (fun v => v) 0
    (c.request.query) (c.request.query) rfl known (.inr (.inl rfl)) (BitVec.add_zero _) (e.geometry.queryAligned) (fun _ => rfl) (by decide) rfl
  dsimp only at h
  rw [obs, value] at h
  exact ⟨_,h.1,h.2.1,h.2.2,advancePc c.base 8 9 t .x5 _ rfl,rfl,
    advanceKnown _ _ _ _ _ (by decide),fun _ h k d => advanceRegOther _ _ _ _ _ h k d⟩

theorem loadAt10 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 10))
    (ptr : t.regs.get? .x5 = some (streamPtr c))
    (value : mappedBytes (p.view t) (c.streamField) 8 = c.request.peerIndex) :
    ∃ u, ClosedStep c p t u (wrapperEvent c 10) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 11) ∧
      u.mem = t.mem ∧ u.regs.get? .x5 = some (c.request.peerIndex) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → u.regs.get? r = t.regs.get? r := by
  have known := read5 (prepare c.base 10 t) _ ((prepareRead (by decide)).trans ptr)
  have obs : observed c.base (siteAt 10) t = wrapperEvent c 10 := by
    change (⟨_, _, (t.regs.get? .x5).map (fun x => _)⟩ : Observation) = _
    rw [ptr]
    have h : streamPtr c + 56#64 = c.streamField := streamAddr c
    change (⟨_, _, some (false, streamPtr c + 56#64, 8)⟩ : Observation) = _
    rw [h]; rfl
  have h := e.closedLoad stable loaded 10 pc (.Regidx 5) (.Regidx 5) .x5 (fun v => v) 56
    (streamPtr c) (c.streamField) rfl known (.inr (.inr (.inl rfl))) (streamAddr c) (alignedStream e) (fun _ => rfl) (by decide) rfl
  dsimp only at h
  rw [obs, value] at h
  exact ⟨_,h.1,h.2.1,h.2.2,advancePc c.base 10 11 t .x5 _ rfl,rfl,
    advanceKnown _ _ _ _ _ (by decide),fun _ h k d => advanceRegOther _ _ _ _ _ h k d⟩

theorem storeAt11 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 11))
    (ptr : t.regs.get? .x2 = some (c.frameBase))
    (value : t.regs.get? .x5 = some (c.request.peerIndex)) :
    ∃ u, ClosedStep c p t u (wrapperEvent c 11) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 12) ∧
      u.mem = (patchWord t (p.physical (c.slot 4)) (c.request.peerIndex)).mem ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → u.regs.get? r = t.regs.get? r := by
  have known := read2 (prepare c.base 11 t) _ ((prepareRead (by decide)).trans ptr)
  have obs : observed c.base (siteAt 11) t = wrapperEvent c 11 := by
    change (⟨_, _, (t.regs.get? .x2).map (fun x => _)⟩ : Observation) = _
    rw [ptr]
    rfl
  have arg := read5 (prepare c.base 11 t) _ ((prepareRead (by decide)).trans value)
  obtain ⟨run, st, image⟩ := e.closedStore stable loaded 11 pc (.Regidx 5) (.Regidx 2) 32
    (c.request.peerIndex) (c.frameBase) (c.slot 4) rfl arg known (rfl) (slotSafe c 4) (slotAligned e 4)
  rw [obs] at run
  refine ⟨_,run,st,image,?_,storedMem _ _ _ _ _ _,fun _ h k => storeOther _ _ _ _ _ _ h k⟩
  rw [← readyAddress c.base 11 12 rfl]
  exact read_put _ _ _

end Libp2p.GossipInReady.RISCV64
