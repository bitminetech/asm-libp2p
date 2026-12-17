import Requirements.ShellWsaEndARM64Equal
import Proofs.ShellWsaEndARM64Receive
import Proofs.PeerEvictARM64Memory
import Models.ShellWsaEndARM64Contract
namespace Libp2p.ShellWsaEnd.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u v : State} {m n : Memory} {refs more : Nat} {rc : BitVec 32}

theorem complete (e : Boundary b s) (active : initial s = 1) (sent : Sent b s u) (reply : Reply u v rc refs more) :
    ∃ t, Segment b v (after b s rc) t ∧ Preserved s t ∧ Output s t refs more rc ∧
      Footprint s t rc ∧ Bound b s v t rc := by
  obtain ⟨t,seg,abi,status,mem⟩ := receive e sent reply
  refine ⟨t,seg,abi,⟨status,?_,?_⟩,?_,?_,fun _ other => segment_unique other seg rfl⟩
  · rw [mem]
    unfold result reference
    split
    · exact readWordWrite _ _ _
    · refine Eq.trans ((temp sent reply).read64 ?_) active
      exact fun j hj h => frameSep e h ⟨⟨j,hj⟩,rfl⟩
  · rw [reply.released];unfold reference;split <;> rfl
  · intro x localOut other
    rw [mem]
    rcases other with failed|out
    · rw [result,if_neg failed]
      exact (temp sent reply).2.2.2 x localOut
    · exact (finalFrame sent reply).2.2.2 x (fun h => h.elim localOut out)
  · unfold before after;split <;> simp [prefixTrace,exitTrace]

theorem equal : Discv5.Baseline.Equal requirements := by
  have prove (post) (holds : ∀ b s v t refs more rc,
      Preserved s t → Output s t refs more rc → Footprint s t rc →
      Bound b s v t rc → post b s v t refs more rc) : Results post := by
    intro b s refs e owns
    constructor
    · intro idlePath
      have h : initial s = 0 := by simpa [request] using idlePath
      obtain ⟨t,seg,abi,status,mem⟩ := skip e h
      refine ⟨t,seg,abi,status,?_,rfl,?_,?_,fun _ other => segment_unique other seg rfl,?_⟩
      · rw [mem];exact (getField e).trans h
      · rw [mem];exact (saveOK s).2.2.2
      · simp [skipped,prefixTrace,exitTrace]
      · intro y stack ctx eq
        simp [skipped,prefixTrace,exitTrace,frame,field,stack,ctx,eq,idlePath]
    intro started
    have active : initial s = 1 := e.valid.resolve_left (by simpa [request] using started)
    obtain ⟨u,seg,ready,sent⟩ := send e active
    refine ⟨u,seg,ready,owns active,fun _ other => segment_unique other seg rfl,?_⟩
    intro v rc more reply
    obtain ⟨t,tail,abi,out,foot,cost⟩ := complete e active sent reply
    exact ⟨t,tail,holds b s v t refs more rc abi out foot cost⟩
  have ref : ReferenceClaim := by apply prove;intros;assumption
  have mem : MemoryClaim := by apply prove;intros;assumption
  have eff : EffectsClaim := by apply prove;intros;exact ⟨by assumption,by assumption,by assumption⟩
  have pub : PublicTraceClaim := by
    apply prove
    intro b s v t refs more rc _ _ _ _ y stack ctx eq
    simp [before,after,prefixTrace,exitTrace,eq,frame,field,stack,ctx]
  refine ⟨ref,?_,mem,?_,⟨mem,eff⟩,pub,⟨ref,mem⟩,⟨by decide +kernel,pub⟩,eff⟩
  all_goals apply prove;intros;assumption

end Libp2p.ShellWsaEnd.ARM64
