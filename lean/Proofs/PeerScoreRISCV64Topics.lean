import Proofs.PeerScoreRISCV64Body
import Proofs.PeerScoreRISCV64CallPeerIdx
import Proofs.PeerScoreRISCV64IndexRead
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



def loopEvents (c : Call) (i : Nat) : Nat → List Observation
  | 0 => [event c.base 32]
  | n+1 => ([event c.base 32] ++ bodyEvents c i ++ advanceEvents c) ++ loopEvents c (i+1) n

theorem loopTopics (e : Boundary c p s) (lib : Linked c p s) (l : Live c p s t 32)
    (fr : Frame c p s t) (f : File) {i : Nat} (cur : Cursor c t i)
    (n : Nat) (remaining : i + n = c.a.q.topicCount) :
    ∃ u g, Path c t f (loopEvents c i n) u g ∧ Live c p s u 109 ∧ Frame c p s u ∧
      Context c u ∧ g 0 = topics .riscv64 c.a.q i (f 0) n := by
  induction n generalizing i t f with
  | zero =>
    obtain ⟨u,run,live,frame,context⟩ := loopTest e l fr f cur (by omega)
    rw [if_neg (by omega : ¬i < c.a.q.topicCount)] at live
    exact ⟨u,f,.localSteps run,live,frame,context.toContext,rfl⟩
  | succ n ih =>
    have hi : i < c.a.q.topicCount := by omega
    obtain ⟨a,r1,l1,k1,c1⟩ := loopTest e l fr f cur (by omega)
    rw [if_pos hi] at l1
    obtain ⟨b,y,r2,l2,k2,c2,total⟩ := body e lib l1 k1 f c1 hi
    obtain ⟨d,r3,l3,k3,c3⟩ := nextTopic e l2 k2 y c2
    obtain ⟨u,g,r4,l4,k4,c4,result⟩ := ih l3 k3 y c3 (by omega)
    refine ⟨u,g,(((Path.localSteps r1).append r2).append (.localSteps r3)).append r4,l4,k4,c4,?_⟩
    rw [topics,← total]
    exact result

def allTopicEvents (c : Call) :=
  indexPath c ++ indexReadEvents c ++ [event c.base 31 (some (c.a.state + 1352,8))] ++
  loopEvents c 0 c.a.q.topicCount

theorem allTopics (e : Boundary c p s) (lib : Linked c p s) (l : Live c p s t 22)
    (fr : Frame c p s t) (f : File) (cur : Context c t) (peer : t.regs.get? .x10 = some c.a.peer) :
    ∃ u g, Path c t f (allTopicEvents c) u g ∧ Live c p s u 109 ∧ Frame c p s u ∧
      Context c u ∧ g 0 = topics .riscv64 c.a.q 0 (f 0) c.a.q.topicCount := by
  obtain ⟨a,r1,l1,k1,c1,index⟩ := callPeerIdx e lib l fr f cur peer
  obtain ⟨b,r2,l2,k2,c2,ix,zero⟩ := indexRead e l1 k1 f c1 index
  obtain ⟨d,r3,l3,k3,limit⟩ := ld31 e l2 f c2.state
    (k2.same.header e 1352 (by decide) (by decide) e.inputs.topicCount)
  have init : Cursor c d 0 := ⟨c2.change k3 (by decide),
    (k3.gpr .x18 (by decide) (by decide)).trans ix,
    (k3.gpr .x19 (by decide) (by decide)).trans zero,limit⟩
  obtain ⟨u,g,r4,l4,k4,c4,total⟩ := loopTopics e lib l3 (k2.change k3 (by decide)) f init
    c.a.q.topicCount (Nat.zero_add _)
  exact ⟨u,g,((r1.append (.localSteps r2)).append (.localSteps r3)).append r4,l4,k4,c4,total⟩

end Libp2p.PeerScore.RISCV64
