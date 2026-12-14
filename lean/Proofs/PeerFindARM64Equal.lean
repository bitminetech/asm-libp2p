import Proofs.PeerFindARM64Post
import Proofs.PeerFindARM64Value

namespace Libp2p.PeerFind.ARM64
open Arm64

theorem termination : TerminationClaim := by
  intro base s extent table id es b
  obtain ⟨t,events,tr,run,post⟩ := serial b
  exact ⟨t,events,run,run.until b,post.pc,run.count,tr.bound,
    fun _ other => steps_unique other run.count⟩

theorem equal : Discv5.Baseline.Equal requirements where
  reference := by
    intro base s extent table id es b
    obtain ⟨t,events,_,run,post⟩ := serial b
    exact ⟨t,events,run,post.status,post.word⟩
  abi := by
    intro base s extent table id es b
    obtain ⟨t,events,_,run,post⟩ := serial b
    exact ⟨t,events,run,post.abi run⟩
  memorySafety := by
    intro base s extent table id es b
    obtain ⟨t,events,tr,run,post⟩ := serial b
    exact ⟨t,events,run,tr.confined b,post.outside,post.permissions,post.inputs b⟩
  termination := termination
  concurrency := by
    intro base s extent table id es b
    obtain ⟨t,events,_,run,post⟩ := serial b
    have resultOK : ResultOK s t table id es := ⟨post.status,post.word⟩
    refine ⟨t,events,run,post.abi run,resultOK,?_⟩
    intro slots size allowed
    exact ⟨run.path.schedule slots size (fun w hw => (allowed w hw).2.2.2),
      result_progress (post.abi run) resultOK slots.flatten (fun w hw => (allowed w hw).2.1)⟩
  publicTrace := by
    intro base s t extent table x y xs ys b c loc q records
    obtain ⟨u,events,tr,run,post⟩ := serial b
    obtain ⟨v,events',tr',run',post'⟩ := serial c
    rw [← trace_public loc q records tr tr'] at run'
    exact ⟨u,v,events,run,run',post.word.trans ((public_result table q records).trans post'.word.symm)⟩
  disclosure := by
    intro base s extent table id es b
    obtain ⟨t,events,_,run,post⟩ := serial b
    exact ⟨t,events,run,⟨post.status,post.word⟩,post.abi run,post.outside⟩
  timing := ⟨by decide +kernel,ByteComparison.ARM64.equal.timing.1,
    ByteComparison.ARM64.equal.timing.2.1,termination⟩
  effects := by
    intro base s extent table id es b
    obtain ⟨t,events,_,run,post⟩ := serial b
    have ambient := (post.abi run).2.2.2.1
    have trace := congrArg State.trace ambient
    exact ⟨t,events,run,ambient,trace,post.outside⟩

#print axioms equal
end Libp2p.PeerFind.ARM64
