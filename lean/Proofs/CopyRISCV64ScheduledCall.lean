import Proofs.CopyRISCV64Schedule
import Proofs.CopyRISCV64TraceBounds

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintPut.RISCV64 (patchByte)

def peerView (p : Placement) (before : Memory) (peer : Peer) : Memory := fun a =>
  if a < 2^64 ∧ p.physical (BitVec.ofNat 64 a) = peer.1 then UInt8.ofBitVec peer.2 else before a

def applyPeerView (p : Placement) (initial : Memory) (peers : List Peer) : Memory :=
  peers.foldl (peerView p) initial

theorem memoryView_peer (p : Placement) (s : Machine) (peer : Peer) :
    memoryView p (applyPeer s peer) = peerView p (memoryView p s) peer := by
  funext a
  by_cases fit : a < 2^64
  · let addr := BitVec.ofNat 64 a
    by_cases same : p.physical addr = peer.1
    · have test : a < 2^64 ∧ p.physical (BitVec.ofNat 64 a) = peer.1 := ⟨fit, same⟩
      simp only [memoryView, peerView, if_pos fit, if_pos test]
      exact congrArg UInt8.ofBitVec
        (show (p.view (patchByte s peer.1 peer.2)).byteAt addr = _ from
          same ▸ p.view_insert_same s addr peer.2)
    · have test : ¬(a < 2^64 ∧ p.physical (BitVec.ofNat 64 a) = peer.1) := fun h => same h.2
      simp only [memoryView, peerView, if_pos fit, if_neg test]
      exact congrArg UInt8.ofBitVec
        (Libp2p.VarintLength.RISCV64.view_patch_peer p s peer.1 addr peer.2 same)
  · have miss : ¬(a < 2^64 ∧ p.physical (BitVec.ofNat 64 a) = peer.1) := fun h => fit h.1
    simp only [memoryView, peerView, if_neg fit, if_neg miss]

theorem memoryView_peers (p : Placement) (s : Machine) (peers : List Peer) :
    memoryView p (applyPeers s peers) = applyPeerView p (memoryView p s) peers := by
  induction peers generalizing s with
  | nil => rfl
  | cons peer tail ih =>
    rw [applyPeers_cons, ih, memoryView_peer]
    rfl

theorem kept_peers (s : Machine) (peers : List Peer) : Kept s (applyPeers s peers) := by
  induction peers generalizing s with
  | nil => exact Kept.refl _
  | cons peer tail ih =>
    rw [applyPeers_cons]
    exact (show Kept s (applyPeer s peer) from ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩).trans (ih _)

theorem return_peers {s : Machine} {target : Address} (pc : s.regs.get? .PC = some target)
    (peers : List Peer) : (applyPeers s peers).regs.get? .PC = some target := by
  rwa [applyPeers_regs]

theorem status_peers {s : Machine} {n : Nat}
    (status : (GPR.descriptor.get s |>.map BitVec.toNat) = some n) (peers : List Peer) :
    (GPR.descriptor.get (applyPeers s peers) |>.map BitVec.toNat) = some n := by
  rwa [GPR.getPeers]

theorem invoke_scheduled {p : Placement} {base arg src dst target : Address} {s : Machine}
    {inputs : List Region}
    (boundary : Boundary p s base inputs ⟨dst, (readCopyJob p s arg).stateExtent.toNat⟩)
    (code : InvocationCode p base s)
    (pc : s.regs.get? .PC = some (sitePC base 0))
    (argument : GPR.descriptor.get s = some arg)
    (source : GPR.source.get s = some src) (destination : GPR.dest.get s = some dst)
    (context : Layout (readCopyJob p s arg).toJob src.toNat dst.toNat)
    (descriptor : (⟨arg, 48⟩ : Region) ∈ inputs) (descriptorValid : arg.toNat + 48 ≤ 2^64)
    (descriptorAligned : arg.toNat % 8 = 0)
    (sourceInput : (⟨src, (readCopyJob p s arg).sourceExtent.toNat⟩ : Region) ∈ inputs)
    (stateInput : (⟨dst, (readCopyJob p s arg).stateExtent.toNat⟩ : Region) ∈ inputs)
    (isolated : IsolatedWrites p ⟨dst, (readCopyJob p s arg).stateExtent.toNat⟩)
    (link : s.regs.get? .x1 = some target) (even : Sail.BitVec.access target 0 = 0#1)
    (outside : ∀ i : Index, sitePC base i ≠ target)
    (groups : List (List Peer))
    (size : groups.length = (callTrace (readCopyJob p s arg) src dst).length + 1)
    (safe : SafeBatch p base inputs ⟨dst, (readCopyJob p s arg).stateExtent.toNat⟩ groups.flatten) :
    ∃ t events, Scheduled base target groups (callTrace (readCopyJob p s arg) src dst) events s t ∧
      events.flatMap Prod.snd = callAccess (readCopyJob p s arg) arg src dst ∧
      t.regs.get? .PC = some target ∧ Kept s t ∧
      (GPR.descriptor.get t |>.map BitVec.toNat) =
        some (runJob (memoryView p s) (readCopyJob p s arg).toJob src.toNat dst.toNat).1 ∧
      memoryView p t = applyPeerView p
        (runJob (memoryView p s) (readCopyJob p s arg).toJob src.toNat dst.toNat).2 groups.flatten := by
  obtain ⟨serial, first, certificate, frame, status, output⟩ :=
    invoke_reference boundary code pc argument source destination context descriptor descriptorValid
      descriptorAligned sourceInput stateInput isolated link even outside
  obtain ⟨events, closed, _, accesses⟩ := certificate.close first.returned outside
  have schedule := closed.schedule [] groups size (by simp [SafeBatch]) safe
  refine ⟨applyPeers serial groups.flatten, events, ?_, accesses, return_peers first.returned _,
    frame.stable.1.trans (kept_peers _ _), status_peers status _, ?_⟩
  · simpa only [applyPeers_nil, List.nil_append] using schedule
  · rw [memoryView_peers, output]

#print axioms invoke_scheduled

end Libp2p.Copy.RISCV64
