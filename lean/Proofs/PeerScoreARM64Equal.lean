import Requirements.PeerScoreARM64Equal
import Proofs.PeerScoreARM64Safe
import Proofs.PeerScoreARM64Unique
import Proofs.PeerScoreARM64Bounds
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {es : List Event}

theorem Execution.unique (e : Entry c s) (a : Execution c s es t) {xs}
    (b : Execution c s xs u) : t = u ∧ es = xs :=
  (a.1.chain e.env e.linked).unique a.2 (b.1.chain e.env e.linked) b.2

theorem verified (e : Entry c s) (run : Execution c s es t) :
    es = events c ∧ Value c t ∧ Restored c s t ∧ Safe c es ∧ Same c s t.mem := by
  obtain ⟨v,path,regs,same,out⟩ := complete e.env e.linked
  obtain ⟨rfl,rfl⟩ := run.unique e (xs:=events c) (u:=v) ⟨path,regs.pc⟩
  exact ⟨rfl,⟨regs.status,out⟩,regs,safe e.env,same⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have val : ReferenceClaim := fun _ _ e _ _ run => (verified e run).2.1
  have abi : ABIClaim := fun _ _ e _ _ run => (verified e run).2.2.1
  have mem : MemoryClaim :=
    ⟨PeerIdx.ARM64.equal, Params.ARM64.equal, PeerTopicAt.ARM64.equal, IpCount.ARM64.equal,
      fun _ _ e _ _ run => (verified e run).2.2.2⟩
  have term : TerminationClaim := by
    refine ⟨PeerIdx.ARM64.equal.termination, Params.ARM64.equal.termination, PeerTopicAt.ARM64.equal.termination, IpCount.ARM64.equal.termination, ?_⟩
    intro c s e
    obtain ⟨u,path,regs,_,_⟩ := complete e.env e.linked
    exact ⟨events c,u,⟨path,regs.pc⟩,bounded c,fun _ _ other => other.unique e ⟨path,regs.pc⟩⟩
  have concurrent : ConcurrencyClaim := by
    intro c s e es t run
    obtain ⟨_,_,_,access,same⟩ := verified e run
    exact ⟨access,fun _ apart p own => same.cells p (apart _ own)⟩
  have publicTrace : PublicTraceClaim :=
    fun c => ⟨events c, fun _ e _ _ run => (verified e run).1⟩
  have disc : DisclosureClaim :=
    ⟨publicTrace,fun _ _ e _ _ run => ⟨(verified e run).2.1,(verified e run).2.2.2.2⟩⟩
  have effects : EffectsClaim := by
    intro c s e es u run
    obtain ⟨_,value,regs,_,same⟩ := verified e run
    have eq := congrArg State.trace regs.preserved.1
    exact ⟨value,regs,same,eq⟩
  have localTiming : instructions.all timingSafe = true := by decide +kernel
  exact ⟨val,abi,mem,term,concurrent,publicTrace,disc,
    ⟨localTiming,PeerIdx.ARM64.equal.timing, Params.ARM64.equal.timing, PeerTopicAt.ARM64.equal.timing, IpCount.ARM64.equal.timing,publicTrace⟩,effects⟩

#print axioms equal

end Libp2p.PeerScore.ARM64
