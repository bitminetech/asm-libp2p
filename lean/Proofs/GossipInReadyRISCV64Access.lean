import Proofs.GossipInReadyRISCV64Finish
import Proofs.QEventRISCV64Support
import Proofs.QEventRISCV64Interleavings

noncomputable section
namespace Libp2p.GossipInReady.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites patchWord mappedBytes_peers patchWord_commute_peers
  region_contains_offset view_patch_peer patchByte)

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

variable {c : Call} {p : Mapping} {s t u v : Machine} {n : Nat} {save : Fin 5 → Address}


def EventSafe (c : Call) (p : Mapping) (o : Observation) : Prop :=
  match o.data with
  | none => True
  | some (w,a,n) => Access c p w a n

theorem safeWord (e : Initial c p s) (w : Bool) (a : Address)
    (h : if w then c.writable a else c.readable a) : Access c p w a 8 := by
  have read : c.readable a := by
    cases w
    · exact h
    · exact .inl h
  refine ⟨rfl,h,?_,e.ordinaryReads _ read⟩
  exact e.toEntry.dataSpan read

theorem safeSlot (e : Initial c p s) (w : Bool) (i : Fin 6) :
    Access c p w (c.slot i.val) 8 := by
  apply safeWord e
  cases w
  · exact .inl (.inl ⟨i,rfl⟩)
  · exact .inl ⟨i,rfl⟩

theorem streamSafe (e : Initial c p s) :
    ∀ o ∈ (StreamIndex.RISCV64.trace c.streamCall).map (streamEvent c.base), EventSafe c p o := by
  intro o h
  obtain ⟨ev,hev,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hev
  have pcTest (a : Address) (k : Nat) (small : k < 32) :
      (a + BitVec.ofNat 64 k == a + 32#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro eq
    have nat := congrArg BitVec.toNat ((BitVec.add_right_inj a).mp eq)
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : k < 2^64)] at nat
    change k = 32 at nat
    omega
  simp only [StreamIndex.RISCV64.path,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try exact True.intro
  · change Access c p (streamEntry c.base + BitVec.ofNat 64 0 == streamEntry c.base + 32#64)
      c.request.query 8
    rw [pcTest _ _ (by decide)]
    exact safeWord e false _ (.inr (.inl rfl))
  · change Access c p (streamEntry c.base + BitVec.ofNat 64 2 == streamEntry c.base + 32#64)
      (address c.request.state StreamIndex.streamOffsetField) 8
    rw [pcTest _ _ (by decide)]
    exact safeWord e false _ (.inr (.inr (.inr (.inl rfl))))
  · exact safeSlot e _ 3

theorem peerSafe (e : Initial c p s) :
    ∀ o ∈ (PeerAt.RISCV64.trace c.peerCall).map (peerEvent c.base), EventSafe c p o := by
  intro o h
  obtain ⟨ev,hev,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hev
  have pcTest (a : Address) (k : Nat) (small : k < 16) :
      (a + BitVec.ofNat 64 k == a + 16#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro eq
    have nat := congrArg BitVec.toNat ((BitVec.add_right_inj a).mp eq)
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : k < 2^64)] at nat
    change k = 16 at nat
    omega
  simp only [PeerAt.RISCV64.path,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try exact True.intro
  · exact safeSlot e _ 4
  · change Access c p (peerEntry c.base + BitVec.ofNat 64 2 == peerEntry c.base + 16#64)
      (address c.request.state PeerAt.peerOffsetField) 8
    rw [pcTest _ _ (by decide)]
    exact safeWord e false _ (.inr (.inr (.inr (.inr rfl))))
  · exact safeSlot e _ 5

theorem wrapperSafe (e : Initial c p s) (i : Fin 27) :
    EventSafe c p (wrapperEvent c i) := by
  have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 := by omega
  rcases casesI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try exact True.intro
  · exact safeSlot e true 0
  · exact safeSlot e true 1
  · exact safeSlot e true 2
  · exact safeSlot e false 1
  · exact safeSlot e false 2
  · exact safeWord e false _ (.inr (.inl rfl))
  · exact safeWord e false _ (.inr (.inr (.inl rfl)))
  · exact safeSlot e true 4
  · exact safeSlot e false 5
  · exact safeSlot e false 1
  · exact safeSlot e false 3
  · exact safeWord e true _ (.inr (.inr rfl))
  · exact safeWord e false _ (.inl (.inr (.inl rfl)))
  · exact safeWord e true _ (.inr (.inl rfl))
  · exact safeSlot e false 0

theorem accesses (e : Initial c p s) :
    ∀ o ∈ fullTrace c, ∀ w a n, o.data = some (w,a,n) → Access c p w a n := by
  intro o ho w a n data
  have fixed (is : List (Fin 27)) (hit : o ∈ is.map (wrapperEvent c)) : EventSafe c p o := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hit
    exact wrapperSafe e i
  have valid : EventSafe c p o := by
    simp only [fullTrace,List.mem_append] at ho
    rcases ho with (((a|b)|d)|f)|g
    · exact fixed _ a
    · exact streamSafe e _ b
    · exact fixed _ d
    · exact peerSafe e _ f
    · exact fixed _ g
  rw [EventSafe,data] at valid
  exact valid

end Libp2p.GossipInReady.RISCV64
