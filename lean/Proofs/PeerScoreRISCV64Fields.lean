import Proofs.PeerScoreRISCV64Operands
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}

theorem Same.refl (c : Call) (p : Mapping) (t : Machine) : Same c p t t :=
  fun _ _ _ => rfl

theorem Same.later (h : Same c p s t) (eq : u.mem = t.mem) : Same c p s u := by
  intro a ram off
  rw [eq]
  exact h a ram off

theorem Same.store (e : Boundary c p s) (h : Same c p s t) {x : Word}
    (w : c.writable x) (v : Word) : Same c p s (storeWord p t x v) := by
  intro y mapped off
  change (VarintLength.RISCV64.patchWord t (p.physical x) v).mem[y.toNat]? = s.mem[y.toNat]?
  rw [e.flat,ShellPollSet.RISCV64.patchWord_outside]
  · exact h _ mapped off
  · intro j hj eq
    subst y
    exact off (wordOwned e w j hj)

theorem Same.input (h : Same c p s t) (e : Boundary c p s) {a : Word} {n : Nat}
    (read : c.a.readable a n) : mappedBytes (p.view t) a n = mappedBytes (p.view s) a n := by
  apply MplexHeader.RISCV64.mapped_equal
  intro i hi
  have member := (e.geometry.spanRead read).2 _ ⟨i,hi,rfl⟩
  have off : ¬c.owned (a + word i) := by
    rintro (stack|out)
    · exact e.stackApart _ stack member
    rcases read with ⟨j,hj,rfl⟩|⟨rfl,rfl⟩
    · exact e.geometry.stateApart _ out ⟨j + i,by omega,by simp only [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
    · exact e.geometry.timeApart _ out ⟨i,hi,rfl⟩
  unfold Placement.view
  simp only [e.flat,h _ (e.data _ member) off]

theorem Same.operand (h : Same c p s t) (e : Boundary c p s) {a x : Word}
    (read : c.a.readable a 8) (align : a.toNat % 8 = 0) (val : loadWord p s a = x) :
    Operand c p t a x := ⟨.inr read,align,(h.input e read).trans val⟩

theorem Same.header (h : Same c p s t) (e : Boundary c p s) (off : Nat)
    (bound : off + 8 ≤ 2008) (aligned : off % 8 = 0) {x : Word}
    (val : loadWord p s (c.a.state + word off) = x) : Operand c p t (c.a.state + word off) x :=
  h.operand e (e.geometry.headerRead bound) (aligned_offset _ _ e.geometry.stateAligned aligned) val

theorem Same.peer (h : Same c p s t) (e : Boundary c p s) (off : Nat)
    (bound : off + 8 ≤ 184) (aligned : off % 8 = 0) {x : Word}
    (val : loadWord p s (c.a.peer + word off) = x) : Operand c p t (c.a.peer + word off) x :=
  h.operand e (e.geometry.peerRead bound)
    (aligned_offset _ _ (aligned_offset _ _ e.geometry.stateAligned e.geometry.peerSlot.2) aligned) val

theorem Same.cell (h : Same c p s t) (e : Boundary c p s) {i : Nat}
    (hi : i < c.a.q.topicCount) (off : Nat) (bound : off + 8 ≤ 64) (aligned : off % 8 = 0)
    {x : Word} (val : loadWord p s (c.a.cell i + word off) = x) :
    Operand c p t (c.a.cell i + word off) x :=
  h.operand e (e.geometry.cellRead hi bound) (aligned_offset _ _
    (aligned_offset _ _ e.geometry.stateAligned (PeerTopicAt.aligned e.geometry.rows c.a.index i)) aligned) val

theorem Same.params (h : Same c p s t) (e : Boundary c p s) {i : Nat}
    (hi : i < c.a.q.topicCount) (off : Nat) (bound : off + 8 ≤ 136) (aligned : off % 8 = 0)
    {x : Word} (val : loadWord p s (c.a.params i + word off) = x) :
    Operand c p t (c.a.params i + word off) x := by
  have pa : Params.paramsOffset c.a.table i % 8 = 0 := by
    rw [Params.paramsOffset, Nat.add_mod,TopicAt.aligned e.geometry.topics]
    decide
  exact h.operand e (e.geometry.paramsRead hi bound)
    (aligned_offset _ _ (aligned_offset _ _ e.geometry.stateAligned pa) aligned) val

end Libp2p.PeerScore.RISCV64
