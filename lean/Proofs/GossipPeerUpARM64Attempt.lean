import Proofs.GossipPeerUpARM64StreamCongruence
import Proofs.GossipPeerUpARM64StreamFrame
import Proofs.GossipPeerUpARM64Common
namespace Libp2p.GossipPeerUp.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)


theorem attemptReturn (e : CallBoundary b s q) (args : attemptArgs b s u q) (held : Live s u (b+49568)) :
    ∃ t, Piece b s q u t .attempt ∧ Live s t (b+204) ∧
      t.mem = resolveMem b s q ∧ Stable (Rest s q) (saved s q) (resolveMem b s q) ∧
      StreamOpen.Correct q.stream := by
  have en := e.attemptEntry u args
  obtain ⟨t,run,⟨abi,_,mem,foot⟩,ok⟩ := StreamOpen.ARM64.CallerFrame.verified en
  have piece : Piece b s q u t .attempt := ⟨args,en,run⟩
  have site := args.1
  have live : Live s t (b+204) := by
    obtain ⟨pc,env,keep⟩ := abi
    exact ⟨pc.trans site.ret,(congrArg State.status env).trans site.running,
      (congrArg State.sp env).trans site.sp,(keep 29 (by decide)).trans held.fp,
      env.trans held.env,fun j hj a b c => (keep j hj).trans (held.regs j hj a b c)⟩
  let v := invoke s (b+204) (frame s+48) (frame s+88) (attemptMem b s q)
  have memory : t.mem = resolveMem b s q := by
    rw [mem]
    change StreamOpen.ARM64.result (b+49568) u q.stream = StreamOpen.ARM64.result (b+49568) v q.stream
    exact StreamOpen.ARM64.callerCongruence _ _ _ _ site.mem site.state site.input args.2 site.sp site.fp site.ret
  have change : Stable (StreamOpen.ARM64.owned u q.stream) u.mem t.mem := foot
  rw [site.mem,memory] at change
  refine ⟨t,piece,live,memory,?_,ok⟩
  apply thenWrite (attemptSafe e)
  apply widen change
  intro x hx
  rcases e.attemptSpace u args x hx with h|h
  · exact .inr h
  · have edge : frame s+88 = frame s+48+word 40 := by unfold word; bv_omega
    rw [edge] at h
    exact .inl (subrange 40 (by decide) h)

theorem openingValue (b : Word) (s : State) (q : Request) :
    Memory.read64 (resolveMem b s q) (frame s+88) = opened q := by
  unfold resolveMem StreamOpen.ARM64.result StreamOpen.reference
  have dst : StreamOpen.ARM64.out (invoke s (b+204) (frame s+48) (frame s+88) (pack s q.stream (cleared b s q))) = (frame s+88) := rfl
  rw [dst]
  unfold opened StreamOpen.opened StreamOpen.outcome
  split
  · exact readWordWrite _ _ _
  split
  · exact readWordWrite _ _ _
  split <;> exact readWordWrite _ _ _

end Libp2p.GossipPeerUp.ARM64
