import Proofs.GossipInReadyRISCV64Control

noncomputable section
namespace Libp2p.GossipInReady.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites address_offset region_contains_offset)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {c : Call} {p : Mapping} {s t u v : Machine}

def streamPtr (c : Call) : Address := c.request.state + c.request.streamOffset
def peerPtr (c : Call) : Address := address c.request.state c.request.peerOffset

theorem streamAddr (c : Call) : streamPtr c + 56#64 = c.streamField := by
  unfold streamPtr Call.streamField address streamPeerField
  rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem inboundAddr (c : Call) : peerPtr c + 88#64 = c.request.inboundAddress := by
  unfold peerPtr Input.inboundAddress address peerInboundField
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem flagsAddr (c : Call) : peerPtr c + 72#64 = c.request.flagsAddress := by
  unfold peerPtr Input.flagsAddress address peerFlagsField
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem alignedStream (e : Entry c p s) : c.streamField.toNat % 8 = 0 := by
  refine stateAddressAligned e.geometry (streamPeerWithin e.geometry) ?_
  obtain ⟨idx, _, eq⟩ := e.geometry.stream
  rw [eq, Nat.add_mod, StreamAt.aligned e.geometry.streams idx]
  decide

theorem alignedInbound (e : Entry c p s) : c.request.inboundAddress.toNat % 8 = 0 := by
  refine stateAddressAligned e.geometry (peerFieldsWithin e.geometry).2 ?_
  unfold Input.peerOffset
  rw [Nat.add_mod, PeerAt.aligned e.geometry.peers]
  decide

theorem alignedFlags (e : Entry c p s) : c.request.flagsAddress.toNat % 8 = 0 := by
  refine stateAddressAligned e.geometry (peerFieldsWithin e.geometry).1 ?_
  unfold Input.peerOffset
  rw [Nat.add_mod, PeerAt.aligned e.geometry.peers]
  decide

theorem storedMem (p : Mapping) (base : Address) (i : Fin 27) (s : Machine) (a v : Address) :
    (storeAdvanced p base i s a v).mem = (patchWord s (p.physical a) v).mem :=
  VarintLength.RISCV64.patchWord_mem_congr _ _ _ _ rfl

theorem storeAt1 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 1))
    (ptr : t.regs.get? .x2 = some (c.frameBase))
    (value : t.regs.get? .x1 = some (c.returnPC)) :
    ∃ u, ClosedStep c p t u (wrapperEvent c 1) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 2) ∧
      u.mem = (patchWord t (p.physical (c.slot 0)) (c.returnPC)).mem ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → u.regs.get? r = t.regs.get? r := by
  have known := read2 (prepare c.base 1 t) _ ((prepareRead (by decide)).trans ptr)
  have obs : observed c.base (siteAt 1) t = wrapperEvent c 1 := by
    change (⟨_, _, (t.regs.get? .x2).map (fun x => _)⟩ : Observation) = _
    rw [ptr]
    rfl
  have arg := read1 (prepare c.base 1 t) _ ((prepareRead (by decide)).trans value)
  obtain ⟨run, st, image⟩ := e.closedStore stable loaded 1 pc (.Regidx 1) (.Regidx 2) 0
    (c.returnPC) (c.frameBase) (c.slot 0) rfl arg known (rfl) (slotSafe c 0) (slotAligned e 0)
  rw [obs] at run
  refine ⟨_,run,st,image,?_,storedMem _ _ _ _ _ _,fun _ h k => storeOther _ _ _ _ _ _ h k⟩
  rw [← readyAddress c.base 1 2 rfl]
  exact read_put _ _ _

theorem storeAt2 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 2))
    (ptr : t.regs.get? .x2 = some (c.frameBase))
    (value : t.regs.get? .x10 = some (c.request.state)) :
    ∃ u, ClosedStep c p t u (wrapperEvent c 2) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 3) ∧
      u.mem = (patchWord t (p.physical (c.slot 1)) (c.request.state)).mem ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → u.regs.get? r = t.regs.get? r := by
  have known := read2 (prepare c.base 2 t) _ ((prepareRead (by decide)).trans ptr)
  have obs : observed c.base (siteAt 2) t = wrapperEvent c 2 := by
    change (⟨_, _, (t.regs.get? .x2).map (fun x => _)⟩ : Observation) = _
    rw [ptr]
    rfl
  have arg := read10 (prepare c.base 2 t) _ ((prepareRead (by decide)).trans value)
  obtain ⟨run, st, image⟩ := e.closedStore stable loaded 2 pc (.Regidx 10) (.Regidx 2) 8
    (c.request.state) (c.frameBase) (c.slot 1) rfl arg known (rfl) (slotSafe c 1) (slotAligned e 1)
  rw [obs] at run
  refine ⟨_,run,st,image,?_,storedMem _ _ _ _ _ _,fun _ h k => storeOther _ _ _ _ _ _ h k⟩
  rw [← readyAddress c.base 2 3 rfl]
  exact read_put _ _ _

theorem storeAt3 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 3))
    (ptr : t.regs.get? .x2 = some (c.frameBase))
    (value : t.regs.get? .x11 = some (c.request.query)) :
    ∃ u, ClosedStep c p t u (wrapperEvent c 3) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base 4) ∧
      u.mem = (patchWord t (p.physical (c.slot 2)) (c.request.query)).mem ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → u.regs.get? r = t.regs.get? r := by
  have known := read2 (prepare c.base 3 t) _ ((prepareRead (by decide)).trans ptr)
  have obs : observed c.base (siteAt 3) t = wrapperEvent c 3 := by
    change (⟨_, _, (t.regs.get? .x2).map (fun x => _)⟩ : Observation) = _
    rw [ptr]
    rfl
  have arg := read11 (prepare c.base 3 t) _ ((prepareRead (by decide)).trans value)
  obtain ⟨run, st, image⟩ := e.closedStore stable loaded 3 pc (.Regidx 11) (.Regidx 2) 16
    (c.request.query) (c.frameBase) (c.slot 2) rfl arg known (rfl) (slotSafe c 2) (slotAligned e 2)
  rw [obs] at run
  refine ⟨_,run,st,image,?_,storedMem _ _ _ _ _ _,fun _ h k => storeOther _ _ _ _ _ _ h k⟩
  rw [← readyAddress c.base 3 4 rfl]
  exact read_put _ _ _

end Libp2p.GossipInReady.RISCV64
