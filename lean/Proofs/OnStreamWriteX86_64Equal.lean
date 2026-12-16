import Proofs.OnStreamWriteX86_64Bound
namespace Libp2p.OnStreamWrite.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
attribute [local instance] AppStream.X86_64.fixedPlacement AppStream.X86_64.fixedStream
open StreamQueue.X86_64 (weaken self)

theorem probeView (e : Boundary r b s q) (i : Nat) (hi : i+8 ≤ q.row.extent) :
    AppStream.X86_64.wordAt (probe b s) i = q.row.read i :=
  stateAt e (scratchWrites (linked b s)) i hi

theorem probeHandle (e : Boundary r b s q) :
    AppStream.X86_64.handle (probe b s) = q.row.handle :=
  (eventAt e (scratchWrites (linked b s)) 16 (by decide)).trans e.fields.1.1

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q bytes es w len et p a act sp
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
  have slotEq : slot s = slot t := by unfold slot; rw [f]
  refine ⟨x,y,left,right,?_,?_,?_,?_⟩
  · have h : stages q = stages w := by
      unfold stages
      have sel : selectPath q = selectPath w := rfl
      rw [sel]
      split <;> split <;> split <;> split <;> grind
    rw [h]
    apply List.map_congr_left
    intro i _
    simp only [event,slotEq,f,p,a,sp]
    rfl
  · exact AppStream.X86_64.publicTrace es.lookupEntry et.lookupEntry p
      (congrArg (·+16) a) (congrArg (·+40) f) slotEq
      ((probeHandle es).trans (probeHandle et).symm)
      (fun i hi _ => (probeView es i hi).trans (probeView et i hi).symm)
  · rintro ⟨k,g⟩
    obtain ⟨_,_,_,_,eq⟩ := StreamQueue.X86_64.tracePublic (queueRights r) (b+69664) (queueState b s q)
      (queueState b t w) q.queue bytes (queueBoundary es k g) len
      (congrArg (·+32) a) (queueBoundary et k (fit.mp g)) p (congrArg (·+24) f) slotEq
    exact eq
  · intro bad
    obtain ⟨_,_,_,_,eq⟩ := StreamAbort.X86_64.publicTrace r (b-2096) (abortState b s q)
      (abortState b t w) q.abort (abortBoundary es bad) (abortBoundary et (reject.mp bad))
      p (congrArg (·+40) f) slotEq act
    exact eq

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨_,run,_,_,_,foot⟩ := verified e
    exact ⟨_,run,foot,AppStream.X86_64.equal,StreamQueue.X86_64.equal,StreamAbort.X86_64.equal⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,_,m,_⟩ := verified e
    exact ⟨_,run,abi,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,
    AppStream.X86_64.equal.timing,StreamQueue.X86_64.equal.timing,
    StreamAbort.X86_64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨t,run,abi,z,m,_⟩ := verified e
  · exact ⟨t,run,z,outcome e.valid,m⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound e,fun _ other => unique e other run⟩
  · exact ⟨t,run,z,m⟩


end Libp2p.OnStreamWrite.X86_64
