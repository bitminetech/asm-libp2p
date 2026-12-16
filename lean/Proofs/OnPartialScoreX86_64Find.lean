import Proofs.OnPartialScoreX86_64Calls
namespace Libp2p.OnPartialScore.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)



private theorem endsAt {rights : TopicFind.X86_64.Rights} {base stop : Val}
    {s t : Cpu} {events : List Observation}
    (run : TopicFind.X86_64.FirstReturn rights base stop s events t) : t.rip = stop := by
  induction run with
  | done _ ret => exact ret
  | next _ _ _ _ _ _ _ ih => exact ih

theorem lookup (e : Boundary r b s q) (good : connected q) (held : Held s u)
    (atSite : AtCall s u (b-43792) (b+94) (ptr s) (arg s) (searching b s q))
    (output : out u = frame s+32) :
    ∃ v, Piece r b s q u v .find ∧ Live s v (b+94) ∧ v.mem = located b s q := by
  have entry := e.findEntry good u atSite output
  obtain ⟨v,exec,_,_,live,sp,regs,_,memory⟩ := TopicFind.X86_64.call entry
  refine ⟨v,⟨atSite.state,atSite.input,output,atSite.sp,entry,exec⟩,
    ⟨(endsAt exec).trans atSite.ret,live,?_,?_⟩,?_⟩
  · rw [sp,atSite.sp,link]; bv_omega
  · unfold TopicFind.X86_64.Preserved at regs
    unfold Held Kept at held
    simp [Kept,regs,held]
  · refine memory.trans ?_
    change write u.mem (out u) (topic q) = _
    rw [atSite.mem,output]; rfl

end Libp2p.OnPartialScore.X86_64
