import Proofs.OnStreamWriteARM64Bound
namespace Libp2p.OnStreamWrite.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)
attribute [local instance] AppStream.ARM64.fixedPlacement AppStream.ARM64.fixedStream

theorem probeView (e : CallBoundary b s q) (i : Nat) (hi : i+8 ≤ q.row.extent) :
    AppStream.ARM64.wordAt (probe b s) i = q.row.read i :=
  stateAt e (widen (savedAll s) (fun _ h => .inl h)) i hi

theorem probeHandle (e : CallBoundary b s q) :
    AppStream.ARM64.handle (probe b s) = q.row.handle :=
  (eventAt e (widen (savedAll s) (fun _ h => .inl h)) 16 (by decide)).trans e.fields.1.1

theorem publicTrace : PublicTraceClaim := by
  intro b s t q bytes es w len et p a act sp
  obtain ⟨x,left,_⟩ := verified es
  obtain ⟨y,right,_⟩ := verified et
  have size : q.queue.count = w.queue.count := len
  have fit : Fits q ↔ Fits w := by unfold Fits; rw [size]
  have same : Active q ↔ Active w := Iff.rfl
  have reject : Reject q ↔ Reject w := by
    unfold Reject StreamQueue.Sufficient
    rw [fit,size]
    rfl
  have f : frame s = frame t := by unfold frame; rw [sp]
  refine ⟨x,y,left,right,?_,?_,?_,?_⟩
  · have h : stages q = stages w := by
      unfold stages
      have sel : selectPath q = selectPath w := rfl
      rw [sel]
      split <;> split <;> split <;> split <;> grind
    rw [h]
    apply List.map_congr_left
    intro i _
    simp only [event,f,p,a]
    rfl
  · exact AppStream.ARM64.publicTrace es.lookupEntry et.lookupEntry p
      (congrArg (·+16) a) (congrArg (·+56) f) f
      ((probeHandle es).trans (probeHandle et).symm)
      (fun i hi _ => (probeView es i hi).trans (probeView et i hi).symm)
  · rintro ⟨k,g⟩
    obtain ⟨_,_,_,_,eq⟩ := StreamQueue.ARM64.tracePublic (b+64496) (queueState b s q)
      (queueState b t w) q.queue bytes (queueBoundary es k g) len
      (congrArg (·+32) a) (queueBoundary et k (fit.mp g)) p (congrArg (·+40) f) f
    exact eq
  · intro r
    obtain ⟨_,_,_,_,eq⟩ := StreamAbort.ARM64.publicTrace (b-2208) (abortState b s q)
      (abortState b t w) q.abort (abortBoundary es r) (abortBoundary et (reject.mp r))
      p (congrArg (·+56) f) f act
    exact eq

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨_,run,_,_,_,foot⟩ := verified e
    exact ⟨_,run,foot,AppStream.ARM64.equal,StreamQueue.ARM64.equal,StreamAbort.ARM64.equal⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,_,m,_⟩ := verified e
    exact ⟨_,run,abi,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,
    AppStream.ARM64.equal.timing,StreamQueue.ARM64.equal.timing,
    StreamAbort.ARM64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨t,run,abi,z,m,_⟩ := verified e
  · exact ⟨t,run,z,outcome e.valid,m⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound e,fun _ other => unique e other run⟩
  · exact ⟨t,run,z,m⟩

end Libp2p.OnStreamWrite.ARM64
