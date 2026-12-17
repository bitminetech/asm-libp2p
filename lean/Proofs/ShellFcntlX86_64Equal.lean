import Requirements.ShellFcntlX86_64Equal
import Proofs.ShellFcntlX86_64Receive
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.ShellFcntl.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u v : Cpu} {prior mode : ShellFcntl.Flags} {rc err : BitVec 32} {last : Option (BitVec 32)}

theorem segment_unique {xs ys : List Observation}
    (h : Segment r b s xs t) (g : Segment r b s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | stop => cases g <;> simp_all
  | next i pc live fetch grant exec rest ih =>
    cases g with
    | stop => simp at len
    | next j _ _ fetch' _ _ rest' =>
      have same := Option.some.inj (fetch.symm.trans fetch')
      rw [← same] at rest'
      exact ih rest' (Nat.succ.inj len)

theorem complete (e : Boundary r b s) (sent : Sent b s u)
    (reply : Reply u v rc err (initial s) prior mode last) :
    ∃ t, Segment r b v (after b s) t ∧ Preserved s t ∧ Output s t prior mode last rc err ∧
      Footprint s t ∧ Bound r b s v t := by
  obtain ⟨t,seg,abi,status,mem⟩ := receive e sent reply
  refine ⟨t,seg,abi,⟨status,?_,?_,?_⟩,?_,?_,fun _ other => segment_unique other seg rfl⟩
  · rw [mem];exact readStored _ _ _
  · rw [reply.setting];by_cases h : rc = 0 <;> simp [reference,h]
  · rw [reply.error];rfl
  · unfold Footprint
    rw [mem]
    exact (resultFrame sent reply)
  · simp [before,after]

theorem equal : Discv5.Baseline.Equal requirements := by
  have prove (post) (holds : ∀ r b s v t p m l rc err,
      Preserved s t → Output s t p m l rc err → Footprint s t →
      Bound r b s v t → post r b s v t p m l rc err) : Results post := by
    intro r b s prior e
    obtain ⟨u,seg,ready,sent⟩ := send e
    refine ⟨u,seg,ready,fun _ other => segment_unique other seg rfl,?_⟩
    intro v rc err mode last reply
    obtain ⟨t,tail,abi,out,foot,cost⟩ := complete e sent reply
    exact ⟨t,tail,holds r b s v t prior mode last rc err abi out foot cost⟩
  have ref : ReferenceClaim := by apply prove;intros;assumption
  have mem : MemoryClaim := by apply prove;intros;assumption
  have eff : EffectsClaim := by apply prove;intros;exact ⟨by assumption,by assumption,by assumption⟩
  have pub : PublicTraceClaim := by
    apply prove
    intro r b s v t p m l rc err _ _ _ _ y fr fd cmd arg dst sp eq
    simp [before,after,link,fr,fd,cmd,arg,dst,sp,eq]
  refine ⟨ref,?_,mem,?_,⟨mem,eff⟩,pub,⟨ref,mem⟩,⟨by decide +kernel,pub⟩,eff⟩
  all_goals apply prove;intros;assumption

end Libp2p.ShellFcntl.X86_64
