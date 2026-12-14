import Proofs.OnAppScoreRISCV64Schedule

noncomputable section
namespace Libp2p.OnAppScore.RISCV64
set_option maxRecDepth 14000
set_option maxHeartbeats 6200000
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open MplexHeader.RISCV64 (Outside physicalApart)
open VarintLength.RISCV64 (address_offset region_contains_offset applyPeerWrites applyPeerWrites_regs)
variable [placement : Placement] [peerPlacement : Peer.RISCV64.Placement]

open Peer.RISCV64 (leafCall gateSites gateWord)
def sameHeader (c : Call) (p q : Mapping) (s t : Machine) : Prop :=
  Slot.Handle.index (c.handle p s) < c.geometry.count →
    c.header p s (c.geometry.start + Slot.Handle.index (c.handle p s) * Peer.stride) =
    c.header q t (c.geometry.start + Slot.Handle.index (c.handle q t) * Peer.stride)

omit placement peerPlacement in
theorem lookup_same {c : Call} {p q : Mapping} {s t : Machine}
    (handle : c.handle p s = c.handle q t) (header : sameHeader c p q s t) :
    Slot.lookup (Peer.slotTable c.geometry) (c.header p s) (c.handle p s) =
      Slot.lookup (Peer.slotTable c.geometry) (c.header q t) (c.handle q t) ∧
    c.score p s = c.score q t := by
  unfold sameHeader at header
  rw [← handle] at header
  unfold Call.score Slot.lookup Peer.lookup
  rw [← handle]
  by_cases valid : Slot.Handle.index (c.handle p s) < c.geometry.count
  · have h := header valid
    have pos : Slot.recordOffset (Peer.slotTable c.geometry) (Slot.Handle.index (c.handle p s)) =
        c.geometry.start + Slot.Handle.index (c.handle p s) * Peer.stride := rfl
    simp only [pos, h, and_self]
  · simp only [show (Peer.slotTable c.geometry).count = c.geometry.count from rfl, if_neg valid, and_self]

theorem child_trace {c : Call} {p q : Mapping} {s t : Machine} (b : Boundary c p s)
    (handle : c.handle p s = c.handle q t) (header : sameHeader c p q s t) :
    Peer.RISCV64.trace (child c p s) p s = Peer.RISCV64.trace (child c p s) q t := by
  let d := child c p s
  let table := Peer.slotTable c.geometry
  have valid := Peer.valid_slot b.geometry
  have same : (leafCall d).handle p s = (leafCall d).handle q t := handle
  have words (inside : Slot.low32 ((leafCall d).handle p s) < Slot.countWord (leafCall d).table) :
      (leafCall d).header p s = (leafCall d).header q t := by
    have bounded : Slot.Handle.index (c.handle p s) < table.count := by
      change Slot.low32 (c.handle p s) < Slot.countWord table at inside
      have countFit : table.count < 2^64 := Slot.count_lt_word valid
      simpa only [BitVec.lt_def,Slot.low32_nat,Slot.countWord,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt countFit] using inside
    have x := header bounded
    rw [← handle] at x
    have off : Slot.offsetWord table (c.handle p s) =
        BitVec.ofNat 64 (Slot.recordOffset table (Slot.Handle.index (c.handle p s))) := by
      unfold Slot.offsetWord
      have addr := (Slot.recordOffset_word table valid bounded).1
      rw [← Slot.low32_nat,BitVec.ofNat_toNat] at addr
      rw [← Slot.low32_nat]
      exact addr
    unfold Slot.RISCV64.Call.header
    rw [← same]
    change mappedBytes (p.view s) (c.node + Slot.offsetWord table (c.handle p s)) 8 =
      mappedBytes (q.view t) (c.node + Slot.offsetWord table (c.handle p s)) 8
    rw [off]
    exact x
  have gate : gateSites d p s = gateSites d q t := by
    by_cases miss : d.raw = 0
    · simp [gateSites,miss]
    · have raw : d.raw = BitVec.ofNat 64
          (Slot.lookup table (c.header p s) (c.handle p s)) := rfl
      have hit : Slot.Handle.index (c.handle p s) < table.count := by
        apply Decidable.byContradiction
        intro outside
        rw [Slot.absent _ _ _ (Nat.le_of_not_gt outside)] at raw
        exact miss raw
      rw [Slot.known_handle _ _ _ hit] at raw
      have addr : d.raw = BitVec.ofNat 64 (Slot.recordOffset table (Slot.Handle.index (c.handle p s))) := by
        split at raw
        · exact raw
        · exact (miss raw).elim
      have g : gateWord d p s = gateWord d q t := by
        unfold gateWord
        rw [Peer.RISCV64.high32_bytes,Peer.RISCV64.high32_bytes,addr]
        have x := header hit
        rw [← handle] at x
        change ((c.header p s (c.geometry.start + Slot.Handle.index (c.handle p s) * Peer.stride)).extractLsb' 32 32).signExtend 64 =
          ((c.header q t (c.geometry.start + Slot.Handle.index (c.handle p s) * Peer.stride)).extractLsb' 32 32).signExtend 64
        rw [x]
      simp only [gateSites,g]
  change Peer.RISCV64.trace d p s = Peer.RISCV64.trace d q t
  simp only [Peer.RISCV64.trace,Peer.RISCV64.afterCall,Peer.RISCV64.leafTrace_eq same words,gate]

theorem Prepared.trace_same {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (pre : Prepared c p s t) :
    Peer.RISCV64.trace (child c p s) p s = Peer.RISCV64.trace (child c p s) p t := by
  apply child_trace b (pre.handle b).symm
  intro valid
  rw [pre.handle b]
  exact (pre.selectedHeader b valid).symm

end Libp2p.OnAppScore.RISCV64
