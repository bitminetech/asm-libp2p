import Requirements.ShellWsaStartARM64Equal
import Proofs.ShellWsaStartARM64Receive
import Proofs.PeerEvictARM64Memory
import Models.ShellWsaStartARM64Contract
namespace Libp2p.ShellWsaStart.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u v : State} {m n : Memory} {refs more : Nat} {rc : BitVec 32}

theorem complete (e : Boundary b s) (sent : Sent b s u) (reply : Reply u v rc refs more) :
    ∃ t, Segment b v (after b s rc) t ∧ Preserved s t ∧ Output s t refs more rc ∧
      Footprint s t rc ∧ Bound b s v t rc := by
  obtain ⟨t,seg,abi,status,mem⟩ := receive e sent reply
  refine ⟨t,seg,abi,⟨status,?_,?_⟩,?_,?_,fun _ other => segment_unique other seg rfl⟩
  · rw [mem]
    unfold result reference
    split
    · exact readWordWrite _ _ _
    · refine Eq.trans ((temp sent reply).read64 ?_) e.fresh
      exact fun j hj h => frameSep e h ⟨⟨j,hj⟩,rfl⟩
  · rw [reply.acquired];unfold reference;split <;> rfl
  · intro x localOut other
    rw [mem]
    rcases other with failed|out
    · rw [result,if_neg failed]
      exact (temp sent reply).2.2.2 x localOut
    · exact (finalFrame sent reply).2.2.2 x (fun h => h.elim localOut out)
  · unfold before after;split <;> simp

theorem equal : Discv5.Baseline.Equal requirements := by
  have prove (post) (holds : ∀ b s v t refs more rc,
      Preserved s t → Output s t refs more rc → Footprint s t rc →
      Bound b s v t rc → post b s v t refs more rc) : Results post := by
    intro b s refs e
    obtain ⟨u,seg,ready,sent⟩ := send e
    refine ⟨u,seg,ready,fun _ other => segment_unique other seg rfl,?_⟩
    intro v rc more reply
    obtain ⟨t,tail,abi,out,foot,cost⟩ := complete e sent reply
    exact ⟨t,tail,holds b s v t refs more rc abi out foot cost⟩
  have ref : ReferenceClaim := by apply prove;intros;assumption
  have mem : MemoryClaim := by apply prove;intros;assumption
  have eff : EffectsClaim := by apply prove;intros;exact ⟨by assumption,by assumption,by assumption⟩
  have pub : PublicTraceClaim := by
    apply prove
    intro b s v t refs more rc _ _ _ _ y stack ctx
    simp [before,after,data,frame,field,stack,ctx]
  refine ⟨ref,?_,mem,?_,⟨mem,eff⟩,pub,⟨ref,mem⟩,⟨by decide +kernel,pub⟩,eff⟩
  all_goals apply prove;intros;assumption

end Libp2p.ShellWsaStart.ARM64
