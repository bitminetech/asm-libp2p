import Requirements.ShellPollWindowsX86_64Equal
import Proofs.ShellPollWindowsX86_64Receive
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.ShellPollWindows.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u v : Cpu} {rc : BitVec 32}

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

theorem complete {y : Cpu} (e : Boundary r b s) (h : Returned s y)
    (reply : Reply u v (initial s) rc)
    (same : ∀ a, records (initial s) a → y.mem.read a = v.mem.read a)
    (route : if rc.getLsbD 31 then y.rip = b+42 else
      y.rip = b+28 ∧ y.regs.rax.setWidth 32 = rc) :
    ∃ t, Segment r b y (after b s (rc.getLsbD 31)) t ∧ Preserved s t ∧ Output s v t rc ∧
      Footprint s t ∧ Bound r b s y t rc := by
  obtain ⟨t,seg,abi,status,mem⟩ := receive e h route
  refine ⟨t,seg,abi,⟨status,?_,reply.valid,?_⟩,?_,?_,fun _ other => segment_unique other seg rfl⟩
  · rw [mem];exact readStored _ _ _
  · intro x hx
    rw [mem]
    have g : Stable (VarintPut.X86_64.Region (output s) 8) y.mem (result s y rc) :=
      (show Stable (Region (output s) 8) y.mem y.mem from fun _ _ => rfl).word (fun _ hp => hp)
    exact (g x (fun hp => (e.outFree _ hp).2 hx)).trans (same _ hx)
  · unfold Footprint
    rw [mem]
    exact (resultFrame h rc)
  · cases rc.getLsbD 31 <;> simp [before,fallback,after]

theorem equal : Discv5.Baseline.Equal requirements := by
  have prove (post : Post) (holds : ∀ r b s v y t rc,
      Preserved s t → Output s v t rc → Footprint s t →
      Bound r b s y t rc → post r b s v y t rc) : Results post := by
    intro r b s e
    obtain ⟨u,seg,ready,sent⟩ := send e
    refine ⟨u,seg,ready,fun _ other => segment_unique other seg rfl,?_⟩
    intro v rc reply
    have h := returned sent reply
    have pc := reply.resume.trans sent.resume
    split
    · rename_i neg
      have bit : (v.regs.rax.setWidth 32).getLsbD 31 = true := by rw [reply.outcome,neg]
      obtain ⟨w,path,call,next⟩ := sleepCall e h pc bit
      refine ⟨w,(initial s).timeout,by rw [reference,if_pos neg],path,call,
        fun _ other => segment_unique other path rfl,?_⟩
      intro y slept
      obtain ⟨hy,py,stable⟩ := next y slept
      obtain ⟨t,tail,abi,out,foot,cost⟩ :=
        complete e hy reply (fun a ha => stable a (e.recordFree _ ha)) (by rw [if_pos neg];exact py)
      exact ⟨t,tail,holds r b s v y t rc abi out foot cost⟩
    · rename_i pos
      refine ⟨by rw [reference,if_neg pos],?_⟩
      obtain ⟨t,tail,abi,out,foot,cost⟩ :=
        complete e h reply (fun _ _ => rfl) (by rw [if_neg pos];exact ⟨pc,reply.outcome⟩)
      exact ⟨t,tail,holds r b s v v t rc abi out foot cost⟩
  have ref : ReferenceClaim := by apply prove;intros;assumption
  have mem : MemoryClaim := by apply prove;intros;assumption
  have eff : EffectsClaim := by apply prove;intros;exact ⟨by assumption,by assumption,by assumption⟩
  have pub : PublicTraceClaim := by
    apply prove
    intro r b s v y t rc _ _ _ _ z stack num ms out eq
    simp [before,after,fallback,link,frame,stack,num,ms,out,eq]
  refine ⟨ref,?_,mem,?_,⟨mem,eff⟩,pub,⟨ref,mem⟩,⟨by decide +kernel,pub⟩,eff⟩
  all_goals apply prove;intros;assumption

end Libp2p.ShellPollWindows.X86_64
