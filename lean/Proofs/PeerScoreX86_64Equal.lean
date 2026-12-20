import Requirements.PeerScoreX86_64Equal
import Proofs.PeerScoreX86_64Safe
import Proofs.PeerScoreX86_64Unique
import Proofs.PeerScoreX86_64Bounds
namespace Libp2p.PeerScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y v : Word}
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

variable {es : List Event}

theorem Execution.unique (e : Entry rights c s) (a : Execution rights c s es t) {xs}
    (b : Execution rights c s xs u) : t = u ∧ es = xs :=
  (a.1.chain e.env e.linked).unique a.2 (b.1.chain e.env e.linked) b.2

theorem verified (e : Entry rights c s) (run : Execution rights c s es t) :
    es = events c ∧ Value c t ∧ Restored c s t ∧ Safe c es ∧ Same c s t.mem := by
  obtain ⟨v,path,regs,same,out⟩ := complete e.env e.linked
  obtain ⟨rfl,rfl⟩ := run.unique e (xs:=events c) (u:=v) ⟨path,regs.pc⟩
  exact ⟨rfl,⟨regs.status,out⟩,regs,safe e.env,same⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have val : ReferenceClaim := fun _ _ _ e _ _ run => (verified e run).2.1
  have abi : ABIClaim := fun _ _ _ e _ _ run => (verified e run).2.2.1
  have mem : MemoryClaim :=
    ⟨PeerIdx.X86_64.equal, Params.X86_64.equal, PeerTopicAt.X86_64.equal, IpCount.X86_64.equal,
      fun _ _ _ e _ _ run => (verified e run).2.2.2⟩
  have term : TerminationClaim := by
    refine ⟨PeerIdx.X86_64.equal.termination, Params.X86_64.equal.termination, PeerTopicAt.X86_64.equal.termination, IpCount.X86_64.equal.termination, ?_⟩
    intro rights c s e
    obtain ⟨u,path,regs,_,_⟩ := complete e.env e.linked
    exact ⟨events c,u,⟨path,regs.pc⟩,bounded c,fun _ _ other => other.unique e ⟨path,regs.pc⟩⟩
  have concurrent : ConcurrencyClaim := by
    intro rights c s e es t run
    obtain ⟨_,_,_,access,same⟩ := verified e run
    exact ⟨access,fun _ apart p own => same p (apart _ own)⟩
  have publicTrace : PublicTraceClaim :=
    fun c => ⟨events c, fun _ _ e _ _ run => (verified e run).1⟩
  have disc : DisclosureClaim :=
    ⟨publicTrace,fun _ _ _ e _ _ run => ⟨(verified e run).2.1,(verified e run).2.2.2.2⟩⟩
  have effects : EffectsClaim := by
    intro rights c s e es u run
    obtain ⟨_,value,regs,access,same⟩ := verified e run
    exact ⟨value,regs,same,access⟩
  have localTiming : instructions.all timingSafe = true := by decide +kernel
  exact ⟨val,abi,mem,term,concurrent,publicTrace,disc,
    ⟨localTiming,PeerIdx.X86_64.equal.timing, Params.X86_64.equal.timing, PeerTopicAt.X86_64.equal.timing, IpCount.X86_64.equal.timing,publicTrace⟩,effects⟩

#print axioms equal

end Libp2p.PeerScore.X86_64
