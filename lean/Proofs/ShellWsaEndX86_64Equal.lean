import Requirements.ShellWsaEndX86_64Equal
import Proofs.ShellWsaEndX86_64Receive
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.ShellWsaEnd.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u v : Cpu} {refs more : Nat} {rc : BitVec 32}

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

theorem complete (e : Boundary r b s) (active : initial s = 1) (sent : Sent b s u) (reply : Reply u v rc refs more) :
    ∃ t, Segment r b v (after b s rc) t ∧ Preserved s t ∧ Output s t refs more rc ∧
      Footprint s t rc ∧ Bound r b s v t rc := by
  obtain ⟨t,seg,abi,status,mem⟩ := receive e sent reply
  refine ⟨t,seg,abi,⟨status,?_,?_⟩,?_,?_,fun _ other => segment_unique other seg rfl⟩
  · rw [mem]
    unfold reference
    split
    · exact readStored _ _ _
    · exact ((nativeFrame sent reply).read (fieldSep e)).trans active
  · rw [reply.released];unfold reference;split <;> rfl
  · intro x localOut other
    rw [mem]
    split
    · rename_i success
      have h : Stable (owned s) s.mem v.mem :=
        fun a ha => nativeFrame sent reply a (fun h => ha (.inl h))
      exact (h.word (p:=field s) (v:=0) (fun _ g => .inr g)) x
        (fun h => h.elim localOut (other.resolve_left (fun f => f success)))
    · exact nativeFrame sent reply x localOut
  · unfold before after;split <;> simp [prefixTrace,exitTrace]

theorem equal : Discv5.Baseline.Equal requirements := by
  have prove (post) (holds : ∀ r b s v t refs more rc,
      Preserved s t → Output s t refs more rc → Footprint s t rc →
      Bound r b s v t rc → post r b s v t refs more rc) : Results post := by
    intro r b s refs e owns
    constructor
    · intro idlePath
      have h : initial s = 0 := by simpa [request] using idlePath
      obtain ⟨t,seg,abi,status,mem⟩ := skip e h
      refine ⟨t,seg,abi,status,?_,rfl,?_,?_,fun _ other => segment_unique other seg rfl,?_⟩
      · rw [mem];exact h
      · rw [mem];intros;rfl
      · simp [skipped,prefixTrace,exitTrace]
      · intro y stack ctx eq
        simp [skipped,prefixTrace,exitTrace,frame,field,stack,ctx,eq,idlePath]
    intro started
    have active : initial s = 1 := e.valid.resolve_left (by simpa [request] using started)
    obtain ⟨u,seg,ready,sent⟩ := send e active
    refine ⟨u,seg,ready,owns active,fun _ other => segment_unique other seg rfl,?_⟩
    intro v rc more reply
    obtain ⟨t,tail,abi,out,foot,cost⟩ := complete e active sent reply
    exact ⟨t,tail,holds r b s v t refs more rc abi out foot cost⟩
  have ref : ReferenceClaim := by apply prove;intros;assumption
  have mem : MemoryClaim := by apply prove;intros;assumption
  have eff : EffectsClaim := by apply prove;intros;exact ⟨by assumption,by assumption,by assumption⟩
  have pub : PublicTraceClaim := by
    apply prove
    intro r b s v t refs more rc _ _ _ _ y stack ctx eq
    simp [before,after,prefixTrace,exitTrace,eq,frame,field,link,stack,ctx]
  refine ⟨ref,?_,mem,?_,⟨mem,eff⟩,pub,⟨ref,mem⟩,⟨by decide +kernel,pub⟩,eff⟩
  all_goals apply prove;intros;assumption

end Libp2p.ShellWsaEnd.X86_64
