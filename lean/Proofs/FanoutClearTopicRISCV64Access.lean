import Proofs.FanoutClearTopicRISCV64Finish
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

theorem safeSlot (e : Initial c p s) (w : Bool) (i : Fin 8) :
    Access c p w (c.slot i.val) 8 := by
  apply safeWord e
  cases w
  · exact .inl (.inl ⟨i,rfl⟩)
  · exact .inl ⟨i,rfl⟩

theorem leafSafe (e : Initial c p s) :
    ∀ o ∈ (PeerTopicAt.RISCV64.trace c.peerTopic).map (leafEvent c), EventSafe c p o := by
  intro o h
  obtain ⟨ev,hev,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hev
  have pcTest (a : Address) (k : Nat) (small : k < 22) :
      (a + BitVec.ofNat 64 k == a + 22#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro eq
    have nat := congrArg BitVec.toNat ((BitVec.add_right_inj a).mp eq)
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : k < 2^64)] at nat
    change k = 22 at nat
    omega
  simp only [PeerTopicAt.RISCV64.path,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try exact True.intro
  · change Access c p (leaf c.base + BitVec.ofNat 64 0 == leaf c.base + 22#64)
      (address c.request.state PeerTopicAt.topicCountField) 8
    rw [pcTest _ _ (by decide)]
    exact safeWord e _ _ (.inr (.inr (.inr (.inr (.inl rfl)))))
  · exact safeSlot e _ 5
  · have eq : c.slot 5 + 8#64 = c.slot 6 := by
      unfold Call.slot address
      rw [BitVec.add_assoc]
      rfl
    change Access c p _ (c.slot 5 + 8#64) 8
    rw [eq]
    exact safeSlot e _ 6
  · change Access c p (leaf c.base + BitVec.ofNat 64 16 == leaf c.base + 22#64)
      (address c.request.state PeerTopicAt.peerTopicOffsetField) 8
    rw [pcTest _ _ (by decide)]
    exact safeWord e _ _ (.inr (.inr (.inr (.inr (.inr rfl)))))
  · exact safeSlot e _ 7

theorem wrapperSafe (e : Initial c p s) (i : Fin 39)
    (active : i.val = 21 ∨ i.val = 25 → n < c.request.peers) :
    EventSafe c p (wrapperEvent c n i) := by
  have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 := by omega
  rcases casesI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try exact True.intro
  · exact safeSlot e true 0
  · exact safeSlot e true 1
  · exact safeSlot e true 2
  · exact safeSlot e true 3
  · exact safeSlot e true 4
  · exact safeWord e false _ (.inr (.inl rfl))
  · exact safeWord e false _ (.inr (.inr (.inl rfl)))
  · exact safeWord e false _ (.inr (.inr (.inr (.inl rfl))))
  · exact safeSlot e true 5
  · exact safeSlot e true 6
  · exact safeSlot e false 7
  · exact safeWord e false _ (.inl (.inr (.inl ⟨n,active (by decide),rfl⟩)))
  · exact safeWord e true _ (.inr (.inl ⟨n,active (by decide),rfl⟩))
  · exact safeWord e false _ (.inl (.inr (.inr rfl)))
  · exact safeWord e true _ (.inr (.inr rfl))
  · exact safeSlot e false 4
  · exact safeSlot e false 3
  · exact safeSlot e false 2
  · exact safeSlot e false 1
  · exact safeSlot e false 0

theorem accesses (e : Initial c p s) :
    ∀ o ∈ fullTrace c, ∀ w a n, o.data = some (w,a,n) → Access c p w a n := by
  have fixed (is : List (Fin 39)) (away : ∀ i ∈ is, ¬(i.val = 21 ∨ i.val = 25)) :
      ∀ o ∈ is.map (wrapperEvent c 0), EventSafe c p o := by
    intro o ho
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ho
    exact wrapperSafe e i (fun bad => False.elim (away i hi bad))
  intro o ho w a n data
  have valid : EventSafe c p o := by
    rcases List.mem_append.mp ho with before|last
    · rcases List.mem_append.mp before with start|body
      · exact fixed [0,1,2,3,4,5,6,7,8,9,10] (by decide) o start
      · obtain ⟨k,hk,inside⟩ := List.mem_flatMap.mp body
        have row (is : List (Fin 39)) (hit : o ∈ is.map (wrapperEvent c k)) :
            EventSafe c p o := by
          obtain ⟨i,_,rfl⟩ := List.mem_map.mp hit
          exact wrapperSafe e i (fun _ => List.mem_range.mp hk)
        simp only [iteration,List.mem_append] at inside
        rcases inside with (((a|b)|d)|f)|g
        · exact row _ a
        · exact leafSafe e _ b
        · exact row _ d
        · exact row _ f
        · exact row _ g
    · exact fixed [11,12,31,32,33,34,35,36,37,38] (by decide) o last
  rw [EventSafe,data] at valid
  exact valid

theorem referenceOutside (e : Entry c p s) (a : Address)
    (outside : ∀ b, c.state.Contains b → p.physical b ≠ a) (valid : n ≤ c.request.peers) :
    (referenceMemory c p s n).mem[a.toNat]? = s.mem[a.toNat]? := by
  have unaffected (m : Machine) (o : Nat) (fit : o + 8 ≤ c.request.bytes)
      (h : c.writable (address c.request.state o)) (v : Address) :
      (patchWord m (p.physical (address c.request.state o)) v).mem[a.toNat]? = m.mem[a.toNat]? := by
    apply ShellPollSet.RISCV64.patchWord_outside
    intro j hj eq
    exact outside _ (stateWordSpan e o fit j hj) ((e.contiguous _ h j hj).trans eq.symm)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [referenceStep]
    split
    · exact (unaffected _ _ (countFits e.geometry) (.inr (.inr rfl)) _).trans
        ((unaffected _ _ (flagsFits e.geometry valid) (.inr (.inl ⟨n,valid,rfl⟩)) _).trans (ih (by omega)))
    · exact ih (by omega)

end Libp2p.FanoutClearTopic.RISCV64
