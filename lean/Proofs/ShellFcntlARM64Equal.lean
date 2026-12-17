import Requirements.ShellFcntlARM64Equal
import Proofs.ShellFcntlARM64Receive
import Proofs.PeerEvictARM64Memory
import Models.ShellFcntlARM64Contract
namespace Libp2p.ShellFcntl.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u v : State} {m n : Memory} {prior mode : ShellFcntl.Flags} {rc err : BitVec 32} {last : Option (BitVec 32)}

theorem complete (e : Boundary b s) (sent : Sent b s u)
    (reply : Reply u v rc err (initial s) prior mode last) :
    ∃ t, Segment b v (after b s) t ∧ Preserved s t ∧ Output s t prior mode last rc err ∧
      Footprint s t ∧ Bound b s v t := by
  obtain ⟨t,seg,abi,status,mem⟩ := receive e sent reply
  refine ⟨t,seg,abi,⟨status,?_,?_,?_⟩,?_,?_,fun _ other => segment_unique other seg rfl⟩
  · rw [mem];exact readWordWrite _ _ _
  · rw [reply.setting];by_cases h : rc = 0 <;> simp [reference,h]
  · rw [reply.error];rfl
  · unfold Footprint
    rw [mem]
    exact (resultFrame sent reply).2.2.2
  · simp [before,after]

theorem equal : Discv5.Baseline.Equal requirements := by
  have prove (post) (holds : ∀ b s v t p m l rc err,
      Preserved s t → Output s t p m l rc err → Footprint s t →
      Bound b s v t → post b s v t p m l rc err) : Results post := by
    intro b s prior e
    obtain ⟨u,seg,ready,sent⟩ := send e
    refine ⟨u,seg,ready,fun _ other => segment_unique other seg rfl,?_⟩
    intro v rc err mode last reply
    obtain ⟨t,tail,abi,out,foot,cost⟩ := complete e sent reply
    exact ⟨t,tail,holds b s v t prior mode last rc err abi out foot cost⟩
  have ref : ReferenceClaim := by apply prove;intros;assumption
  have mem : MemoryClaim := by apply prove;intros;assumption
  have eff : EffectsClaim := by apply prove;intros;exact ⟨by assumption,by assumption,by assumption⟩
  have pub : PublicTraceClaim := by
    apply prove
    intro b s v t p m l rc err _ _ _ _ y fr fd cmd arg dst eq
    simp [before,after,fr,fd,cmd,arg,dst,eq]
  refine ⟨ref,?_,mem,?_,⟨mem,eff⟩,pub,⟨ref,mem⟩,⟨by decide +kernel,pub⟩,eff⟩
  all_goals apply prove;intros;assumption

end Libp2p.ShellFcntl.ARM64
