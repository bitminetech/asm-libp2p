import Proofs.PeerFindARM64Entry

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event)
open MplexHeader (Disjoint Span subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open Discv5.Baseline (Region)
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

structure FrameChanges (sp : Address) (m n : Memory) : Prop where
  read : ∀ p k, m.canRead p k = true → n.canRead p k = true
  write : ∀ p k, n.canWrite p k = m.canWrite p k
  perm : ∀ a, n.perm a = m.perm a
  away : ∀ p k, Disjoint p k (below sp) 176 → Agree n m p k

structure Changes (sp : Address) (m n : Memory) : Prop extends FrameChanges sp m n where
  saved : Agree n m sp 96

variable {sp base p : Address} {m n o : Memory}

theorem FrameChanges.refl (sp : Address) (m : Memory) : FrameChanges sp m m :=
  ⟨fun _ _ h => h, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem FrameChanges.write_at (h : FrameChanges sp m n) (v : Address)
    (inside : ∀ a, Span p 8 a → Span (below sp) 176 a) :
    FrameChanges sp m (n.write64 p v) :=
  ⟨fun q k g => write64_canRead _ _ _ _ _ (h.read q k g),
    fun q k => (canWrite_word n p v q k).trans (h.write q k),
    fun a => by simp only [Memory.write64, VarintLength.ARM64.write8_perm, h.perm],
    fun q k d => (h.away q k d).write64 (fun a ha hb => d a ha (inside a hb))⟩

theorem FrameChanges.trans (h : FrameChanges sp m n) (j : FrameChanges sp n o) :
    FrameChanges sp m o :=
  ⟨fun a k g => j.read a k (h.read a k g), fun a k => (j.write a k).trans (h.write a k),
    fun a => (j.perm a).trans (h.perm a),
    fun a k d => (j.away a k d).trans (h.away a k d)⟩

theorem FrameChanges.stack (h : FrameChanges sp m n) (g : StackGrant sp m) :
    StackGrant sp n :=
  ⟨g.low,g.high,g.aligned,fun i b => h.read _ _ (g.reads i b),
   fun i b => (h.write _ _).trans (g.writes i b),
   ⟨h.read _ _ g.nestedRead.1,h.read _ _ g.nestedRead.2⟩,
   ⟨(h.write _ _).trans g.nestedWrite.1,(h.write _ _).trans g.nestedWrite.2⟩⟩

theorem FrameChanges.code (h : FrameChanges sp m n) (g : CodeGrant base sp m) :
    CodeGrant base sp n :=
  ⟨image_agree g.self (h.away _ _ g.wrapperAway),
    ByteComparison.ARM64.Agree.comparisonImage (h.away _ _ g.comparisonAway) g.comparison,
    ByteComparison.ARM64.Agree.equalImage (h.away _ _ g.equalityAway) g.equality,
    g.wrapperAway,g.comparisonAway,g.equalityAway⟩

theorem FrameChanges.buffer (h : FrameChanges sp m n) (g : IDGrant sp p m) :
    IDGrant sp p n :=
  ⟨g.fit,g.aligned,fun i b => h.read _ _ (g.reads i b),g.separate⟩

theorem Changes.refl (sp : Address) (m : Memory) : Changes sp m m :=
  ⟨FrameChanges.refl sp m, fun _ _ => rfl⟩

theorem Changes.trans (h : Changes sp m n) (j : Changes sp n o) : Changes sp m o :=
  ⟨h.toFrameChanges.trans j.toFrameChanges, j.saved.trans h.saved⟩

theorem Changes.scratch (h : Changes sp m n) (i : Nat) (v : Address)
    (lo : 96 ≤ i) (hi : i + 8 ≤ 152) :
    Changes sp m (n.write64 (sp + BitVec.ofNat 64 i) v) := by
  refine ⟨h.toFrameChanges.write_at v ?_, h.saved.write64 ?_⟩
  · intro a ha
    have u : Span sp 160 a := subspan (offset := i) (by omega) ha
    exact subspan (offset := 16) (size := 160) (by decide) (by rw [pop_below]; exact u)
  · intro a ha hb
    have split := MplexHeader.partition (base := sp) (left := 96) (right := 56) (by decide)
    apply split a ha
    apply subspan (offset := i-96) (size := 8) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le lo]
    exact hb

theorem arguments_changes (s : State) : Changes s.sp s.mem (argumentsMemory s) := by
  unfold argumentsMemory
  refine Changes.scratch ?_ 144 _ (by decide) (by decide)
  refine Changes.scratch ?_ 136 _ (by decide) (by decide)
  refine Changes.scratch ?_ 128 _ (by decide) (by decide)
  refine Changes.scratch ?_ 120 _ (by decide) (by decide)
  refine Changes.scratch ?_ 112 _ (by decide) (by decide)
  refine Changes.scratch ?_ 104 _ (by decide) (by decide)
  refine Changes.scratch ?_ 96 _ (by decide) (by decide)
  exact Changes.refl _ _

theorem nested_changes (s : State) :
    Changes s.sp s.mem (ByteComparison.ARM64.frameMemory s) := by
  have split : Disjoint (below s.sp) 16 s.sp 96 := by
    simpa only [pop_below] using MplexHeader.partition (base := below s.sp)
      (left := 16) (right := 96) (by decide)
  refine ⟨?_, ByteComparison.ARM64.frame_preserves (fun a ha hb => split a hb ha)⟩
  unfold ByteComparison.ARM64.frameMemory
  refine FrameChanges.write_at (FrameChanges.write_at (FrameChanges.refl _ _) _ ?_) _ ?_
  · rintro a ⟨i,hi,eq⟩
    exact ⟨i,by omega,eq⟩
  · exact fun _ ha => subspan (offset := 8) (by decide) ha

#print axioms arguments_changes
#print axioms nested_changes
end Libp2p.PeerFind.ARM64
