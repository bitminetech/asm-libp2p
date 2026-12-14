import Proofs.FanoutClearTopicRISCV64Memory
import Proofs.FanoutClearTopicRISCV64Return
import Proofs.QEventRISCV64Support
import Proofs.QEventRISCV64Interleavings

noncomputable section
namespace Libp2p.FanoutClearTopic.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites patchWord mappedBytes_peers patchWord_commute_peers
  region_contains_offset view_patch_peer patchByte)

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

variable {c : Call} {p : Mapping} {s t u v : Machine} {n : Nat} {save : Fin 5 → Address}


structure Snapshot (c : Call) (p : Mapping) (s t : Machine) (save : Fin 5 → Address) (n : Nat) : Prop where
  outside : OutsideMemory c p t (referenceMemory c p s n)
  slots : ∀ i : Fin 5, mappedBytes (p.view t) (c.slot i.val) 8 = save i

theorem Snapshot.transfer (snap : Snapshot c p s t save n) (mem : u.mem = t.mem) :
    Snapshot c p s u save n := by
  refine ⟨fun a ha => by rw [mem]; exact snap.outside a ha, ?_⟩
  rw [show p.view u = p.view t by simp only [Placement.view,mem]]
  exact snap.slots

theorem Snapshot.scratch (snap : Snapshot c p s t save n) (e : Entry c p s)
    (k : Fin 8) (bound : 5 ≤ k.val) (w : Address) :
    Snapshot c p s (patchWord t (p.physical (c.slot k)) w) save n := by
  exact ⟨fun a ha => (patchFrame (t := t) e k w a ha).trans (snap.outside a ha),
    fun i => (savedAfterScratch (t := t) e i k bound w).trans (snap.slots i)⟩

theorem Snapshot.clearRow (snap : Snapshot c p s t save n) (e : Entry c p s)
    (valid : n < c.request.peers) (marked : member (c.request.flags n) = true) :
    Snapshot c p s (afterCount c p t n) save (n+1) := by
  constructor
  · rw [referenceStep,if_pos marked]
    exact (snap.outside.patch _ _).patch _ _
  · intro i
    apply Eq.trans (savedAfterState (t := afterFlags c p t n) e i _ (countFits e.geometry)
      (.inr (.inr rfl)) _)
    exact (savedAfterState (t := t) e i _ (flagsFits e.geometry valid)
      (.inr (.inl ⟨n,valid,rfl⟩)) _).trans (snap.slots i)

theorem Snapshot.leafInput (snap : Snapshot c p s t save n) (e : Entry c p s)
    (bound : n ≤ c.request.peers) : LeafInput c p t := by
  have word (k : Nat) (small : k + 8 ≤ 2008) :
      PeerTopicAt.RISCV64.word p t (address c.request.state k) =
        c.request.read (address c.request.state k) :=
    (mappedState e snap.outside k (headerFits e small)).trans (referenceHeader e n bound k small)
  exact ⟨by simpa only [address,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using word 0 (by decide),word _ (by decide),word _ (by decide),word _ (by decide)⟩

theorem Snapshot.flags (snap : Snapshot c p s t save n) (e : Entry c p s)
    (valid : n < c.request.peers) :
    mappedBytes (p.view t) (c.request.flagsAddress n) 8 = c.request.flags n :=
  (mappedState e snap.outside _ (flagsFits e.geometry valid)).trans
    (referenceUnprocessed e n n (Nat.le_refl _) valid)

theorem Snapshot.count (snap : Snapshot c p s t save n) (e : Entry c p s)
    (valid : n ≤ c.request.peers) :
    mappedBytes (p.view t) c.request.countAddress 8 = BitVec.ofNat 64 (c.request.remaining n) :=
  (mappedState e snap.outside _ (countFits e.geometry)).trans (referenceCount e n valid)

theorem initialSnapshot (e : Entry c p s) (start : ScanStart c p s t save) :
    Snapshot c p s t save 0 := by
  refine ⟨initialOutsideMemory e start, ?_⟩
  let write (m : Machine) (k : Nat) :=
    if h : k < 5 then patchWord m (p.physical (c.slot k)) (save ⟨k,h⟩) else m
  have stored (k : Nat) (bound : k ≤ 5) (i : Fin 5) (earlier : i.val < k) :
      mappedBytes (p.view ((List.range k).foldl write s)) (c.slot i.val) 8 = save i := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      have fit : k < 5 := by omega
      unfold write
      rw [dif_pos fit]
      have w : c.writable (c.slot k) := .inl ⟨⟨k,by omega⟩,rfl⟩
      by_cases last : i.val = k
      · subst k
        exact MplexHeader.RISCV64.mapped_saved_word p _ _ _ (e.contiguous _ w)
      · have apart := slotDistinct e (⟨i.val,by omega⟩ : Fin 8) ⟨k,by omega⟩ (by
          intro eq
          exact last (congrArg Fin.val eq))
        exact (e.unchanged (t := (List.range k).foldl write s) w _ apart).trans
          (ih (by omega) (by omega))
  rw [show p.view t = p.view ((List.range 5).foldl write s) by simp only [Placement.view,start.memory,write]]
  exact fun i => stored 5 (by decide) i i.isLt

end Libp2p.FanoutClearTopic.RISCV64
