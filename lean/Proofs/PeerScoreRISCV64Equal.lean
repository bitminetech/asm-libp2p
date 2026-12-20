import Requirements.PeerScoreRISCV64Equal
import Proofs.PeerScoreRISCV64Safe
import Proofs.PeerScoreRISCV64Unique
import Proofs.PeerScoreRISCV64Preserved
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



variable {es : List Observation} {g : File}

theorem Execution.unique (e : Entry c p s) (a : Execution c s f es t g) {h xs}
    (b : Execution c s f xs u h) : t = u ∧ g = h ∧ es = xs :=
  (a.1.chain e.linked).unique a.2 (b.1.chain e.linked) b.2

theorem verified (e : Entry c p s) (run : Execution c s f es u g) :
    es = events c ∧ Value c p u ∧ ABI c p s f u g ∧ Safe c es ∧ Same c p s u := by
  obtain ⟨v,h,path,stable,same,restored,pc,out⟩ := complete e.env e.linked f
  obtain ⟨rfl,rfl,rfl⟩ := run.unique e (es:=es) (xs:=events c) (u:=v) (h:=h) ⟨path,pc⟩
  exact ⟨rfl,⟨restored.status,out⟩,⟨restored,path.preserved,stable⟩,safe e.env,same⟩

theorem concurrent : ConcurrencyClaim := by
  intro c p s f entry es u g run other apart
  obtain ⟨_,_,_,access,same⟩ := verified entry run
  refine ⟨fun x h ord => same x ord (apart x h),?_⟩
  intro o mem a n data x cover shared
  rcases access o mem a n data with (⟨rfl,slot⟩ | read) | ⟨rfl,rfl⟩
  · exact False.elim (apart x shared (.inl (entry.env.slot _ slot _ cover)))
  · exact read
  · exact False.elim (apart x shared (.inr cover))

theorem equal : Discv5.Baseline.Equal requirements := by
  have val : ReferenceClaim := fun _ _ _ _ e _ _ _ run => (verified e run).2.1
  have abi : ABIClaim := fun _ _ _ _ e _ _ _ run => (verified e run).2.2.1
  have mem : MemoryClaim :=
    ⟨PeerIdx.RISCV64.equal, Params.RISCV64.equal, PeerTopicAt.RISCV64.equal, IpCount.RISCV64.equal,
      fun _ _ _ _ e _ _ _ run => (verified e run).2.2.2⟩
  have term : TerminationClaim := by
    refine ⟨PeerIdx.RISCV64.equal.termination, Params.RISCV64.equal.termination, PeerTopicAt.RISCV64.equal.termination, IpCount.RISCV64.equal.termination, ?_⟩
    intro c p s f e
    obtain ⟨u,g,path,_,_,_,pc,_⟩ := complete e.env e.linked f
    exact ⟨events c,u,g,⟨path,pc⟩,bounded c,fun _ _ _ other => other.unique e ⟨path,pc⟩⟩
  have publicTrace : PublicTraceClaim :=
    fun c => ⟨events c, fun _ _ _ e _ _ _ run => (verified e run).1⟩
  have disc : DisclosureClaim :=
    ⟨publicTrace,fun _ _ _ _ e _ _ _ run => ⟨(verified e run).2.1,(verified e run).2.2.2.2⟩⟩
  have effects : EffectsClaim := by
    intro c p s f e es u g run
    obtain ⟨_,value,regs,_,same⟩ := verified e run
    exact ⟨value,same,regs,regs.2.2.effects⟩
  have localTiming : sites.all (fun x => timingSafe x.scalar) = true := by decide +kernel
  exact ⟨val,abi,mem,term,concurrent,publicTrace,disc,
    ⟨localTiming,PeerIdx.RISCV64.equal.timing, Params.RISCV64.equal.timing, PeerTopicAt.RISCV64.equal.timing, IpCount.RISCV64.equal.timing,publicTrace⟩,effects⟩

#print axioms equal

end Libp2p.PeerScore.RISCV64
