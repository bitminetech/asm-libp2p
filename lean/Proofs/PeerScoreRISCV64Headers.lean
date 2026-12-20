import Proofs.PeerScoreRISCV64Placement
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Discv5.Baseline
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}



theorem Stable.index (h : Stable p s t) (q : PeerIdx.RISCV64.Stable p t u) :
    Stable p s u := by
  refine ⟨?_,q.1.tags.trans h.tags,q.1.effects.trans h.effects,
    q.1.cycles.trans h.cycles,q.1.choices.trans h.choices,h.ordinary.trans q.2,?_⟩
  · intro r keep fc ms
    have unchanged : PeerIdx.RISCV64.volatile r = false := by
      cases r <;> first | rfl | contradiction
    exact (q.1.registers _ unchanged).trans (h.registers r keep fc ms)
  · rw [q.1.registers .fcsr rfl,q.1.registers .mstatus rfl]
    exact h.control

theorem Stable.parameters (h : Stable p s t) (q : Params.RISCV64.Stable p t u) :
    Stable p s u := by
  refine ⟨?_,q.1.tags.trans h.tags,q.1.effects.trans h.effects,
    q.1.cycles.trans h.cycles,q.1.choices.trans h.choices,h.ordinary.trans q.2,?_⟩
  · intro r keep fc ms
    have unchanged : Params.RISCV64.volatile r = false := by
      cases r <;> first | rfl | contradiction
    exact (q.1.registers _ unchanged).trans (h.registers r keep fc ms)
  · rw [q.1.registers .fcsr rfl,q.1.registers .mstatus rfl]
    exact h.control

theorem Stable.pair (h : Stable p s t) (q : PeerTopicAt.RISCV64.Stable p t u) :
    Stable p s u := by
  refine ⟨?_,q.1.tags.trans h.tags,q.1.effects.trans h.effects,
    q.1.cycles.trans h.cycles,q.1.choices.trans h.choices,h.ordinary.trans q.2,?_⟩
  · intro r keep fc ms
    have unchanged : PeerTopicAt.RISCV64.volatile r = false := by
      cases r <;> first | rfl | contradiction
    exact (q.1.registers _ unchanged).trans (h.registers r keep fc ms)
  · rw [q.1.registers .fcsr rfl,q.1.registers .mstatus rfl]
    exact h.control

theorem Stable.ip (h : Stable p s t) (q : IpCount.RISCV64.Stable p t u) :
    Stable p s u := by
  refine ⟨?_,q.tags.trans h.tags,q.effects.trans h.effects,
    q.cycles.trans h.cycles,q.choices.trans h.choices,h.ordinary.trans q.memory,?_⟩
  · intro r keep fc ms
    have unchanged : IpCount.RISCV64.volatile r = false := by
      cases r <;> first | rfl | contradiction
    exact (q.registers _ unchanged).trans (h.registers r keep fc ms)
  · rw [q.registers .fcsr rfl,q.registers .mstatus rfl]
    exact h.control

theorem Boundary.commonProfile (e : Boundary c p s) (h : Stable p s t) :
    PeerIdx.RISCV64.Profile t := by
  obtain ⟨zca,pad,_,_,mul,sub⟩ := e.profile _ h
  exact ⟨zca,pad,mul,sub⟩

theorem wordExact (n : Nat) (small : n < 2^64) : (word n).toNat = n := by
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

theorem Same.headerValue (h : Same c p s t) (e : Boundary c p s) (off : Nat)
    (bound : off + 8 ≤ 2008) {x : Word}
    (val : loadWord p s (c.a.state + word off) = x) : loadWord p t (c.a.state + word off) = x :=
  (h.input e (e.geometry.headerRead bound)).trans val

theorem Same.peers (h : Same c p s t) (e : Boundary c p s) :
    (loadWord p t (c.a.state + 1328)).toNat = c.a.peers := by
  have hs := e.geometry.stateRange
  have ht := e.geometry.peers.tableFits
  exact (congrArg BitVec.toNat (h.headerValue e 1328 (by decide) e.inputs.peers)).trans (wordExact _ (by omega))

theorem Same.peerCount (h : Same c p s t) (e : Boundary c p s) :
    (loadWord p t (c.a.state + 1336)).toNat = c.a.q.entries.length := by
  have ht := e.geometry.peers.countBound
  unfold PeerAt.maxPeers at ht
  exact (congrArg BitVec.toNat (h.headerValue e 1336 (by decide) e.inputs.peerCount)).trans (wordExact _ (by omega))

theorem Same.topicCount (h : Same c p s t) (e : Boundary c p s) :
    (loadWord p t (c.a.state + 1352)).toNat = c.a.q.topicCount := by
  have ht := e.geometry.topics.countBound
  unfold TopicAt.maxTopics at ht
  exact (congrArg BitVec.toNat (h.headerValue e 1352 (by decide) e.inputs.topicCount)).trans (wordExact _ (by omega))

theorem Same.table (h : Same c p s t) (e : Boundary c p s) :
    (loadWord p t (c.a.state + 1344)).toNat = c.a.table := by
  have hs := e.geometry.stateRange
  have ht := e.geometry.topics.tableFits
  exact (congrArg BitVec.toNat (h.headerValue e 1344 (by decide) e.inputs.table)).trans (wordExact _ (by omega))

theorem Same.rows (h : Same c p s t) (e : Boundary c p s) :
    (loadWord p t (c.a.state + 1360)).toNat = c.a.rows := by
  have hs := e.geometry.stateRange
  have ht := e.geometry.rows.tableFits
  exact (congrArg BitVec.toNat (h.headerValue e 1360 (by decide) e.inputs.rows)).trans (wordExact _ (by omega))

end Libp2p.PeerScore.RISCV64
