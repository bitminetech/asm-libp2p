import Proofs.GossipPeerUpARM64StreamCongruence
import Proofs.GossipPeerUpARM64StreamFrame
import Proofs.OnOpenStreamARM64Pack
namespace Libp2p.OnOpenStream.ARM64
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


theorem attemptReturn (e : CallBoundary b s q) (args : attemptArgs b s u q m) (sel : selected q)
    (cm : Copied b s q m) (st : Stable (Rest s q) (spilled s) m)
    (why : Memory.read64 m (frame s+40) = 4) (held : Live s u (b+7168)) :
    ∃ t, Piece b s q u t .attempt ∧ Live s t (b+264) ∧
      t.mem = attempt b s m q.stream ∧ Stable (Rest s q) (spilled s) (attempt b s m q.stream) ∧
      Memory.read64 (attempt b s m q.stream) (frame s+40) = 4 ∧ StreamOpen.Correct q.stream := by
  have en := e.attemptEntry sel u m cm args
  obtain ⟨t,run,⟨abi,_,mem,foot⟩,ok⟩ := StreamOpen.ARM64.CallerFrame.verified en
  have piece : Piece b s q u t .attempt := ⟨m,args,en,run⟩
  have site := args.1
  have live : Live s t (b+264) := by
    obtain ⟨pc,env,keep⟩ := abi
    exact ⟨pc.trans site.ret,(congrArg State.status env).trans site.running,
      (congrArg State.sp env).trans site.sp,(keep 29 (by decide)).trans held.fp,
      env.trans held.env,fun j hj a b c => (keep j hj).trans (held.regs j hj a b c)⟩
  let v := invoke s (b+264) (frame s+72) (frame s+112) (pack s q.stream m)
  have memory : t.mem = attempt b s m q.stream := by
    rw [mem]
    change StreamOpen.ARM64.result (b+7168) u q.stream = StreamOpen.ARM64.result (b+7168) v q.stream
    exact StreamOpen.ARM64.callerCongruence _ _ _ _ site.mem site.state site.input args.2 site.sp site.fp site.ret
  have change : Stable (StreamOpen.ARM64.owned u q.stream) u.mem t.mem := foot
  rw [site.mem,memory] at change
  refine ⟨t,piece,live,memory,?_,?_,ok⟩
  case refine_2 =>
    apply Eq.trans _ (packKeep e why)
    apply change.read64
    intro j hj h
    rcases e.attemptSpace u m cm args _ h with hd | hout
    · exact separateEdits e (frameWord s 40 (by decide) ⟨⟨j,hj⟩,rfl⟩) hd
    obtain ⟨⟨k,hk⟩,eq⟩ := hout
    change frame s + 40 + word j = frame s + 112 + word k at eq
    unfold word at eq; bv_omega
  apply thenWrite (packSafe st)
  apply widen change
  intro x hx
  rcases e.attemptSpace u m cm args x hx with h|h
  · exact .inr h
  · have edge : frame s+112 = frame s+40+word 72 := by unfold word; bv_omega
    rw [edge] at h
    exact .inl (subrange 72 (by decide) h)

theorem openingValue (m : Memory) (b : Word) (s : State) (q : Request) :
    Memory.read64 (attempt b s m q.stream) (frame s+112) = opened q := by
  unfold attempt StreamOpen.ARM64.result StreamOpen.reference
  have dst : StreamOpen.ARM64.out (invoke s (b+264) (frame s+72) (frame s+112) (pack s q.stream m)) = (frame s+112) := rfl
  rw [dst]
  unfold opened StreamOpen.opened StreamOpen.outcome
  split
  · exact readWordWrite _ _ _
  split
  · exact readWordWrite _ _ _
  split <;> exact readWordWrite _ _ _

end Libp2p.OnOpenStream.ARM64
