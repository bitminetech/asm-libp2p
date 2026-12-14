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


theorem loadAt15 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 15))
    (ptr : t.regs.get? .x2 = some (c.frameBase))
    (value : mappedBytes (p.view t) (c.slot 5) 8 = BitVec.ofNat 64 c.request.peerOffset) :
    ∃ u, ClosedStep c p t u (wrapperEvent c 15) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 16) ∧
      u.mem = t.mem ∧ u.regs.get? .x5 = some (BitVec.ofNat 64 c.request.peerOffset) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → u.regs.get? r = t.regs.get? r := by
  have known := read2 (prepare c.base 15 t) _ ((prepareRead (by decide)).trans ptr)
  have obs : observed c.base (siteAt 15) t = wrapperEvent c 15 := by
    change (⟨_, _, (t.regs.get? .x2).map (fun x => _)⟩ : Observation) = _
    rw [ptr]
    rfl
  have h := e.closedLoad stable loaded 15 pc (.Regidx 2) (.Regidx 5) .x5 (fun v => v) 40
    (c.frameBase) (c.slot 5) rfl known (.inl (slotSafe c 5)) (rfl) (slotAligned e 5) (fun _ => rfl) (by decide) rfl
  dsimp only at h
  rw [obs, value] at h
  exact ⟨_,h.1,h.2.1,h.2.2,advancePc c.base 15 16 t .x5 _ rfl,rfl,
    advanceKnown _ _ _ _ _ (by decide),fun _ h k d => advanceRegOther _ _ _ _ _ h k d⟩

theorem loadAt16 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 16))
    (ptr : t.regs.get? .x2 = some (c.frameBase))
    (value : mappedBytes (p.view t) (c.slot 1) 8 = c.request.state) :
    ∃ u, ClosedStep c p t u (wrapperEvent c 16) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 17) ∧
      u.mem = t.mem ∧ u.regs.get? .x6 = some (c.request.state) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x6 → u.regs.get? r = t.regs.get? r := by
  have known := read2 (prepare c.base 16 t) _ ((prepareRead (by decide)).trans ptr)
  have obs : observed c.base (siteAt 16) t = wrapperEvent c 16 := by
    change (⟨_, _, (t.regs.get? .x2).map (fun x => _)⟩ : Observation) = _
    rw [ptr]
    rfl
  have h := e.closedLoad stable loaded 16 pc (.Regidx 2) (.Regidx 6) .x6 (fun v => v) 8
    (c.frameBase) (c.slot 1) rfl known (.inl (slotSafe c 1)) (rfl) (slotAligned e 1) (fun _ => rfl) (by decide) rfl
  dsimp only at h
  rw [obs, value] at h
  exact ⟨_,h.1,h.2.1,h.2.2,advancePc c.base 16 17 t .x6 _ rfl,rfl,
    advanceKnown _ _ _ _ _ (by decide),fun _ h k d => advanceRegOther _ _ _ _ _ h k d⟩

theorem loadAt18 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 18))
    (ptr : t.regs.get? .x2 = some (c.frameBase))
    (value : mappedBytes (p.view t) (c.slot 3) 8 = c.request.streamIndex) :
    ∃ u, ClosedStep c p t u (wrapperEvent c 18) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 19) ∧
      u.mem = t.mem ∧ u.regs.get? .x6 = some (c.request.streamIndex) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x6 → u.regs.get? r = t.regs.get? r := by
  have known := read2 (prepare c.base 18 t) _ ((prepareRead (by decide)).trans ptr)
  have obs : observed c.base (siteAt 18) t = wrapperEvent c 18 := by
    change (⟨_, _, (t.regs.get? .x2).map (fun x => _)⟩ : Observation) = _
    rw [ptr]
    rfl
  have h := e.closedLoad stable loaded 18 pc (.Regidx 2) (.Regidx 6) .x6 (fun v => v) 24
    (c.frameBase) (c.slot 3) rfl known (.inl (slotSafe c 3)) (rfl) (slotAligned e 3) (fun _ => rfl) (by decide) rfl
  dsimp only at h
  rw [obs, value] at h
  exact ⟨_,h.1,h.2.1,h.2.2,advancePc c.base 18 19 t .x6 _ rfl,rfl,
    advanceKnown _ _ _ _ _ (by decide),fun _ h k d => advanceRegOther _ _ _ _ _ h k d⟩

theorem storeAt19 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 19))
    (ptr : t.regs.get? .x5 = some (peerPtr c))
    (value : t.regs.get? .x6 = some (c.request.streamIndex)) :
    ∃ u, ClosedStep c p t u (wrapperEvent c 19) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 20) ∧
      u.mem = (patchWord t (p.physical (c.request.inboundAddress)) (c.request.streamIndex)).mem ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → u.regs.get? r = t.regs.get? r := by
  have known := read5 (prepare c.base 19 t) _ ((prepareRead (by decide)).trans ptr)
  have obs : observed c.base (siteAt 19) t = wrapperEvent c 19 := by
    change (⟨_, _, (t.regs.get? .x5).map (fun x => _)⟩ : Observation) = _
    rw [ptr]
    have h : peerPtr c + 88#64 = c.request.inboundAddress := inboundAddr c
    change (⟨_, _, some (true, peerPtr c + 88#64, 8)⟩ : Observation) = _
    rw [h]; rfl
  have arg := read6 (prepare c.base 19 t) _ ((prepareRead (by decide)).trans value)
  obtain ⟨run, st, image⟩ := e.closedStore stable loaded 19 pc (.Regidx 6) (.Regidx 5) 88
    (c.request.streamIndex) (peerPtr c) (c.request.inboundAddress) rfl arg known (inboundAddr c) (.inr (.inr rfl)) (alignedInbound e)
  rw [obs] at run
  refine ⟨_,run,st,image,?_,storedMem _ _ _ _ _ _,fun _ h k => storeOther _ _ _ _ _ _ h k⟩
  rw [← readyAddress c.base 19 20 rfl]
  exact read_put _ _ _

theorem loadAt20 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 20))
    (ptr : t.regs.get? .x5 = some (peerPtr c))
    (value : mappedBytes (p.view t) (c.request.flagsAddress) 8 = c.request.read c.request.flagsAddress) :
    ∃ u, ClosedStep c p t u (wrapperEvent c 20) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 21) ∧
      u.mem = t.mem ∧ u.regs.get? .x6 = some (c.request.read c.request.flagsAddress) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x6 → u.regs.get? r = t.regs.get? r := by
  have known := read5 (prepare c.base 20 t) _ ((prepareRead (by decide)).trans ptr)
  have obs : observed c.base (siteAt 20) t = wrapperEvent c 20 := by
    change (⟨_, _, (t.regs.get? .x5).map (fun x => _)⟩ : Observation) = _
    rw [ptr]
    have h : peerPtr c + 72#64 = c.request.flagsAddress := flagsAddr c
    change (⟨_, _, some (false, peerPtr c + 72#64, 8)⟩ : Observation) = _
    rw [h]; rfl
  have h := e.closedLoad stable loaded 20 pc (.Regidx 5) (.Regidx 6) .x6 (fun v => v) 72
    (peerPtr c) (c.request.flagsAddress) rfl known (.inl (.inr (.inl rfl))) (flagsAddr c) (alignedFlags e) (fun _ => rfl) (by decide) rfl
  dsimp only at h
  rw [obs, value] at h
  exact ⟨_,h.1,h.2.1,h.2.2,advancePc c.base 20 21 t .x6 _ rfl,rfl,
    advanceKnown _ _ _ _ _ (by decide),fun _ h k d => advanceRegOther _ _ _ _ _ h k d⟩

theorem storeAt22 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 22))
    (ptr : t.regs.get? .x5 = some (peerPtr c))
    (value : t.regs.get? .x6 = some (resetNegotiation (c.request.read c.request.flagsAddress))) :
    ∃ u, ClosedStep c p t u (wrapperEvent c 22) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 23) ∧
      u.mem = (patchWord t (p.physical (c.request.flagsAddress)) (resetNegotiation (c.request.read c.request.flagsAddress))).mem ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → u.regs.get? r = t.regs.get? r := by
  have known := read5 (prepare c.base 22 t) _ ((prepareRead (by decide)).trans ptr)
  have obs : observed c.base (siteAt 22) t = wrapperEvent c 22 := by
    change (⟨_, _, (t.regs.get? .x5).map (fun x => _)⟩ : Observation) = _
    rw [ptr]
    have h : peerPtr c + 72#64 = c.request.flagsAddress := flagsAddr c
    change (⟨_, _, some (true, peerPtr c + 72#64, 8)⟩ : Observation) = _
    rw [h]; rfl
  have arg := read6 (prepare c.base 22 t) _ ((prepareRead (by decide)).trans value)
  obtain ⟨run, st, image⟩ := e.closedStore stable loaded 22 pc (.Regidx 6) (.Regidx 5) 72
    (resetNegotiation (c.request.read c.request.flagsAddress)) (peerPtr c) (c.request.flagsAddress) rfl arg known (flagsAddr c) (.inr (.inl rfl)) (alignedFlags e)
  rw [obs] at run
  refine ⟨_,run,st,image,?_,storedMem _ _ _ _ _ _,fun _ h k => storeOther _ _ _ _ _ _ h k⟩
  rw [← readyAddress c.base 22 23 rfl]
  exact read_put _ _ _

theorem loadAt24 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 24))
    (ptr : t.regs.get? .x2 = some (c.frameBase))
    (value : mappedBytes (p.view t) (c.slot 0) 8 = c.returnPC) :
    ∃ u, ClosedStep c p t u (wrapperEvent c 24) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 25) ∧
      u.mem = t.mem ∧ u.regs.get? .x1 = some (c.returnPC) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x1 → u.regs.get? r = t.regs.get? r := by
  have known := read2 (prepare c.base 24 t) _ ((prepareRead (by decide)).trans ptr)
  have obs : observed c.base (siteAt 24) t = wrapperEvent c 24 := by
    change (⟨_, _, (t.regs.get? .x2).map (fun x => _)⟩ : Observation) = _
    rw [ptr]
    rfl
  have h := e.closedLoad stable loaded 24 pc (.Regidx 2) (.Regidx 1) .x1 (fun v => v) 0
    (c.frameBase) (c.slot 0) rfl known (.inl (slotSafe c 0)) (rfl) (slotAligned e 0) (fun _ => rfl) (by decide) rfl
  dsimp only at h
  rw [obs, value] at h
  exact ⟨_,h.1,h.2.1,h.2.2,advancePc c.base 24 25 t .x1 _ rfl,rfl,
    advanceKnown _ _ _ _ _ (by decide),fun _ h k d => advanceRegOther _ _ _ _ _ h k d⟩

end Libp2p.GossipInReady.RISCV64
