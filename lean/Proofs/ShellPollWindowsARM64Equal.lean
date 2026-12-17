import Requirements.ShellPollWindowsARM64Equal
import Proofs.ShellPollWindowsARM64Receive
import Proofs.PeerEvictARM64Memory
import Models.ShellPollWindowsARM64Contract
namespace Libp2p.ShellPollWindows.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u v : State} {m n : Memory} {rc : BitVec 32}

theorem complete {y : State} (e : Boundary b s) (h : Returned s y)
    (reply : Reply u v (initial s) rc)
    (same : ∀ a, records (initial s) a → y.mem.cells a = v.mem.cells a)
    (route : if rc.getLsbD 31 then y.pc = b+36 else
      y.pc = b+24 ∧ (y.readReg64 .x0).setWidth 32 = rc) :
    ∃ t, Segment b y (after b s (rc.getLsbD 31)) t ∧ Preserved s t ∧ Output s v t rc ∧
      Footprint s t ∧ Bound b s y t rc := by
  obtain ⟨t,seg,abi,status,mem⟩ := receive e h route
  refine ⟨t,seg,abi,⟨status,?_,reply.valid,?_⟩,?_,?_,fun _ other => segment_unique other seg rfl⟩
  · rw [mem];exact readWordWrite _ _ _
  · intro x hx
    rw [mem]
    have g : Stable (PeerRelease.ARM64.Contains (output s) 8) y.mem (result s y rc) :=
      (Stable.refl _ _).word (fun _ hp => hp)
    exact (g.2.2.2 x (fun hp => (e.outFree _ hp).2 hx)).trans (same _ hx)
  · unfold Footprint
    rw [mem]
    exact (resultFrame h rc).2.2.2
  · cases rc.getLsbD 31 <;> simp [before,fallback,after]

theorem equal : Discv5.Baseline.Equal requirements := by
  have prove (post : Post) (holds : ∀ b s v y t rc,
      Preserved s t → Output s v t rc → Footprint s t →
      Bound b s y t rc → post b s v y t rc) : Results post := by
    intro b s e
    obtain ⟨u,seg,ready,sent⟩ := send e
    refine ⟨u,seg,ready,fun _ other => segment_unique other seg rfl,?_⟩
    intro v rc reply
    have h := returned sent reply
    have pc := reply.resume.trans sent.resume
    split
    · rename_i neg
      have bit : (v.readReg64 .x0).getLsbD 31 = true := (testBit v reply.outcome).trans neg
      obtain ⟨w,path,call,next⟩ := sleepCall e h pc bit
      refine ⟨w,(initial s).timeout,by rw [reference,if_pos neg],path,call,
        fun _ other => segment_unique other path rfl,?_⟩
      intro y slept
      obtain ⟨hy,py,stable⟩ := next y slept
      obtain ⟨t,tail,abi,out,foot,cost⟩ :=
        complete e hy reply (fun a ha => stable a) (by rw [if_pos neg];exact py)
      exact ⟨t,tail,holds b s v y t rc abi out foot cost⟩
    · rename_i pos
      refine ⟨by rw [reference,if_neg pos],?_⟩
      obtain ⟨t,tail,abi,out,foot,cost⟩ :=
        complete e h reply (fun _ _ => rfl) (by rw [if_neg pos];exact ⟨pc,reply.outcome⟩)
      exact ⟨t,tail,holds b s v v t rc abi out foot cost⟩
  have ref : ReferenceClaim := by apply prove;intros;assumption
  have mem : MemoryClaim := by apply prove;intros;assumption
  have eff : EffectsClaim := by apply prove;intros;exact ⟨by assumption,by assumption,by assumption⟩
  have pub : PublicTraceClaim := by
    apply prove
    intro b s v y t rc _ _ _ _ z stack num ms out eq
    simp [before,after,fallback,stack,num,ms,out,eq]
  refine ⟨ref,?_,mem,?_,⟨mem,eff⟩,pub,⟨ref,mem⟩,⟨by decide +kernel,pub⟩,eff⟩
  all_goals apply prove;intros;assumption

end Libp2p.ShellPollWindows.ARM64
