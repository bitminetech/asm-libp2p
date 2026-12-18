import Proofs.GossipPeerUpX86_64StreamCongruence
import Proofs.HeapAllocX86_64Memory
import Proofs.GossipPeerUpX86_64Common
namespace Libp2p.GossipPeerUp.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


theorem attemptReturn (e : Boundary r b s q) (args : attemptArgs b s u q) (held : Kept s u) :
    ∃ t, Piece r b s q u t .attempt ∧ Live s t (b+262) ∧
      t.mem = resolveMem b s q ∧ Stable (Rest s q) (saved s q) (resolveMem b s q) ∧
      StreamOpen.Correct q.stream := by
  have en := e.attemptEntry u args
  obtain ⟨t,run,⟨abi,_,mem,foot⟩,ok⟩ := StreamOpen.X86_64.verified en
  have piece : Piece r b s q u t .attempt := ⟨args,en,run⟩
  have site := args.1
  have live : Live s t (b+262) := by
    obtain ⟨fixed,pc,sp,run⟩ := abi
    change t.rip = ret u at pc
    exact ⟨pc.trans site.ret,run,by rw [sp,site.sp,link,BitVec.sub_add_cancel],keepChain held fixed⟩
  let v := invoke s (b+262) (frame s+64) (frame s+104) (attemptMem b s q)
  have memory : t.mem = resolveMem b s q := by
    rw [mem]
    change StreamOpen.X86_64.result (b+54800) u q.stream = StreamOpen.X86_64.result (b+54800) v q.stream
    exact StreamOpen.X86_64.callerCongruence _ _ _ _ site.mem site.state site.input args.2 site.sp
  have change : Stable (StreamOpen.X86_64.owned u q.stream) u.mem t.mem := foot
  rw [site.mem,memory] at change
  refine ⟨t,piece,live,memory,?_,ok⟩
  apply chain (linkRest (attemptSafe e) (b+262))
  apply weaken change
  intro x hx
  rcases e.attemptSpace u args x hx with h|h
  · exact .inr (.inr h)
  · have edge : frame s+104 = frame s+64+word 40 := by unfold word; bv_omega
    rw [edge] at h
    exact .inl (sub 40 (by decide) h)

theorem openingValue (b : Word) (s : Cpu) (q : Request) :
    read (resolveMem b s q) (frame s+104) = opened q := by
  unfold resolveMem StreamOpen.X86_64.result StreamOpen.reference
  have dst : StreamOpen.X86_64.out (invoke s (b+262) (frame s+64) (frame s+104) (pack s q.stream (cleared b s q))) = (frame s+104) := rfl
  rw [dst]
  unfold opened StreamOpen.opened StreamOpen.outcome
  split
  · exact stored _ _ _
  split
  · exact stored _ _ _
  split <;> exact stored _ _ _

end Libp2p.GossipPeerUp.X86_64
