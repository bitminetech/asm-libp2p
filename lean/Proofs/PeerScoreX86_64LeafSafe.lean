import Proofs.PeerScoreX86_64ScanSafe
namespace Libp2p.PeerScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y v : Word}
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

open X86.SoftFloat
variable {a b d : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 28000000

theorem indexSafe (e : Boundary rights c s) :
    AllIn (Event.allowed c) (indexEvents c) := by
  rw [indexEvents,allMap,allMap]
  intro j hj
  have bound : j < 9 := by
    simp [PeerIdx.X86_64.path] at hj
    omega
  have idx : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Event.allowed,PeerIdx.X86_64.eventAt,allCons,allEmpty,and_true,LeafAllowed,Bool.false_eq_true,if_false,if_true]
    exact stackRead c 48 (by decide) (by decide)
  · simp only [Event.allowed,PeerIdx.X86_64.eventAt,allCons,allEmpty,and_true,LeafAllowed,Bool.false_eq_true,if_false,if_true]
    exact Or.inr (e.geometry.headerRead (k:=1328) (by decide))
  · exact allEmpty
  · exact allEmpty
  · exact allEmpty
  · exact allEmpty
  · simp only [Event.allowed,PeerIdx.X86_64.eventAt,allCons,allEmpty,and_true,LeafAllowed,Bool.false_eq_true,if_false,if_true]
    exact stackWrite c 56 (by decide) (by decide)
  · exact allEmpty
  · simp only [Event.allowed,PeerIdx.X86_64.eventAt,allCons,allEmpty,and_true,LeafAllowed,Bool.false_eq_true,if_false,if_true]
    exact linkRead c

theorem parametersSafe (e : Boundary rights c s) {i : Nat} (hi : i < c.a.q.topicCount) :
    AllIn (Event.allowed c) (parametersEvents c i) := by
  rw [parametersEvents,allMap,allMap]
  intro j hj
  have bound : j < 14 := by
    simp [Params.X86_64.path] at hj
    omega
  have idx : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Event.allowed,Params.X86_64.eventAt,allCons,allEmpty,and_true,LeafAllowed,Bool.false_eq_true,if_false,if_true]
    exact stackRead c 64 (by decide) (by decide)
  · simp only [Event.allowed,Params.X86_64.eventAt,allCons,allEmpty,and_true,LeafAllowed,Bool.false_eq_true,if_false,if_true]
    exact Or.inr (e.geometry.headerRead (k:=1344) (by decide))
  · exact allEmpty
  · exact allEmpty
  · exact allEmpty
  · simp only [Event.allowed,Params.X86_64.eventAt,allCons,allEmpty,and_true,LeafAllowed,Bool.false_eq_true,if_false,if_true]
    change Readable c (c.a.topic i) 8
    apply Or.inr;simpa [word] using e.geometry.topicRead (k:=0) hi (by decide)
  · exact allEmpty
  · simp only [Event.allowed,Params.X86_64.eventAt,allCons,allEmpty,and_true,LeafAllowed,Bool.false_eq_true,if_false,if_true]
    exact Or.inr (e.geometry.topicRead (k:=8) hi (by decide))
  · exact allEmpty
  · simp only [Event.allowed,Params.X86_64.eventAt,allCons,allEmpty,and_true,LeafAllowed,Bool.false_eq_true,if_false,if_true]
    exact Or.inr (e.geometry.headerRead (k:=920) (by decide))
  · exact allEmpty
  · simp only [Event.allowed,Params.X86_64.eventAt,allCons,allEmpty,and_true,LeafAllowed,Bool.false_eq_true,if_false,if_true]
    exact stackWrite c 72 (by decide) (by decide)
  · exact allEmpty
  · simp only [Event.allowed,Params.X86_64.eventAt,allCons,allEmpty,and_true,LeafAllowed,Bool.false_eq_true,if_false,if_true]
    exact linkRead c

theorem pairSafe (e : Boundary rights c s) :
    AllIn (Event.allowed c) (pairEvents c) := by
  rw [pairEvents,allMap,allMap]
  intro j hj
  have bound : j < 8 := by
    simp [PeerTopicAt.X86_64.path] at hj
    omega
  have idx : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Event.allowed,PeerTopicAt.X86_64.eventAt,allCons,allEmpty,and_true,LeafAllowed,Bool.false_eq_true,if_false,if_true]
    exact Or.inr (e.geometry.headerRead (k:=1352) (by decide))
  · simp only [Event.allowed,PeerTopicAt.X86_64.eventAt,allCons,allEmpty,and_true,LeafAllowed,Bool.false_eq_true,if_false,if_true]
    exact stackRead c 64 (by decide) (by decide)
  · simp only [Event.allowed,PeerTopicAt.X86_64.eventAt,allCons,allEmpty,and_true,LeafAllowed,Bool.false_eq_true,if_false,if_true]
    change Readable c (c.frame+64+8) 8
    rw [BitVec.add_assoc];exact stackRead c 72 (by decide) (by decide)
  · exact allEmpty
  · simp only [Event.allowed,PeerTopicAt.X86_64.eventAt,allCons,allEmpty,and_true,LeafAllowed,Bool.false_eq_true,if_false,if_true]
    exact Or.inr (e.geometry.headerRead (k:=1360) (by decide))
  · simp only [Event.allowed,PeerTopicAt.X86_64.eventAt,allCons,allEmpty,and_true,LeafAllowed,Bool.false_eq_true,if_false,if_true]
    exact stackWrite c 80 (by decide) (by decide)
  · exact allEmpty
  · simp only [Event.allowed,PeerTopicAt.X86_64.eventAt,allCons,allEmpty,and_true,LeafAllowed,Bool.false_eq_true,if_false,if_true]
    exact linkRead c


end Libp2p.PeerScore.X86_64
