import Proofs.StreamOpenARM64Stable
import Proofs.StreamOpenARM64Ranges
namespace Libp2p.StreamOpen.ARM64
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



theorem afterAlloc (e : CallBoundary b s q) (args : allocArgs b s u q)
    (held : Live s u (b-72256)) (st : Stable (Rest s q) (saved s) (allocMem b s q)) :
    ∃ t, Piece b s q u t .alloc ∧ Live s t (b+100) ∧ Stable (Rest s q) (saved s) t.mem ∧
      ptr t = 0 ∧ t.mem = (allocated b s q) ∧ StreamNew.Outcome (create q) := by
  obtain ⟨t,piece,abi,foot,ok,mem,correctness⟩ := callAlloc e args
  have site := args.1
  have space := e.allocSpace u args
  have change : Stable (StreamNew.ARM64.owned u (create q)) u.mem t.mem := by
    obtain ⟨x,run,_,_,memory⟩ := StreamNew.ARM64.equal.reference _ _ _ piece.2.1
    have other : Piece b s q u x .alloc := ⟨args,piece.2.1,run⟩
    cases pieceUnique piece other
    rw [memory]
    exact StreamNew.ARM64.openStable piece.2.1
  have live : Live s t (b+100) := by
    obtain ⟨pc,env,keep⟩ := abi
    exact ⟨pc.trans site.ret,(congrArg State.status env).trans site.running,
      (congrArg State.sp env).trans site.sp,(keep 29 (by decide)).trans held.fp,
      env.trans held.env,fun j hj a b c => (keep j hj).trans (held.regs j hj a b c)⟩
  rw [site.mem] at change
  have safe : Stable (Rest s q) (allocMem b s q) t.mem := by
    apply widen change
    intro x hx
    rcases space x hx with h|h
    · exact .inr h
    · have eq : frame s+72 = frame s+48+word 24 := by unfold word; bv_omega
      rw [eq] at h
      exact .inl (subrange 24 (by decide) h)
  exact ⟨t,piece,live,thenWrite st safe,ok,mem,correctness⟩

theorem afterGreet (e : CallBoundary b s q) (test : slot q ≠ 0) (args : greetArgs b s u q)
    (held : Live s u (b-70608)) (st : Stable (Rest s q) (saved s) (greetMem b s q)) :
    ∃ t, Piece b s q u t .greet ∧ Live s t (b+184) ∧ Stable (Rest s q) (saved s) t.mem ∧
      ptr t = StreamMsOut.status (hello q) ∧ t.mem = (offerMem b s q) ∧ StreamMsOut.Correct (hello q) ∧ Stable (edits s q) (greetMem b s q) t.mem := by
  obtain ⟨t,piece,abi,foot,ok,mem,correctness⟩ := callGreet e test args
  have site := args.1
  have space := e.greetSpace test u args
  have change : Stable (StreamMsOut.ARM64.owned u (hello q)) u.mem t.mem := by
    obtain ⟨x,run,_,memory,_⟩ := StreamMsOut.ARM64.equal.reference _ _ _ piece.2.1
    have other : Piece b s q u x .greet := ⟨args,piece.2.1,run⟩
    cases pieceUnique piece other
    rw [memory]
    exact StreamMsOut.ARM64.openStable piece.2.1
  have live : Live s t (b+184) := by
    obtain ⟨pc,env,keep⟩ := abi
    exact ⟨pc.trans site.ret,(congrArg State.status env).trans site.running,
      (congrArg State.sp env).trans site.sp,(keep 29 (by decide)).trans held.fp,
      env.trans held.env,fun j hj a b c => (keep j hj).trans (held.regs j hj a b c)⟩
  rw [site.mem] at change
  have child := widen change space
  have safe : Stable (Rest s q) (greetMem b s q) t.mem := widen child (fun _ h => .inr h)
  exact ⟨t,piece,live,thenWrite st safe,ok,mem,correctness,child⟩

theorem afterOffer (e : CallBoundary b s q) (test : ready q) (args : offerArgs b s u q)
    (held : Live s u (b-71056)) (st : Stable (Rest s q) (saved s) (offerMem b s q)) :
    ∃ t, Piece b s q u t .offer ∧ Live s t (b+200) ∧ Stable (Rest s q) (saved s) t.mem ∧
      ptr t = StreamPropose.status q.offer ∧ t.mem = (offered b s q) ∧ StreamPropose.Correct q.offer ∧ Stable (edits s q) (offerMem b s q) t.mem := by
  obtain ⟨t,piece,abi,foot,ok,mem,correctness⟩ := callOffer e test args
  have site := args
  have space := e.offerSpace test u args
  have change : Stable (StreamPropose.ARM64.owned u q.offer) u.mem t.mem := by
    obtain ⟨x,run,_,memory,_⟩ := StreamPropose.ARM64.equal.reference _ _ _ piece.2.1
    have other : Piece b s q u x .offer := ⟨args,piece.2.1,run⟩
    cases pieceUnique piece other
    rw [memory]
    exact StreamPropose.ARM64.openStable piece.2.1
  have live : Live s t (b+200) := by
    obtain ⟨pc,env,keep⟩ := abi
    exact ⟨pc.trans site.ret,(congrArg State.status env).trans site.running,
      (congrArg State.sp env).trans site.sp,(keep 29 (by decide)).trans held.fp,
      env.trans held.env,fun j hj a b c => (keep j hj).trans (held.regs j hj a b c)⟩
  rw [site.mem] at change
  have child := widen change space
  have safe : Stable (Rest s q) (offerMem b s q) t.mem := widen child (fun _ h => .inr h)
  exact ⟨t,piece,live,thenWrite st safe,ok,mem,correctness,child⟩

theorem afterDispose (e : CallBoundary b s q) (test : release q) (args : disposeArgs b s u q)
    (held : Live s u (b-912)) (st : Stable (Rest s q) (saved s) (disposeMem b s q)) :
    ∃ t, Piece b s q u t .dispose ∧ Live s t (b+400) ∧ Stable (Rest s q) (saved s) t.mem ∧
      ptr t = 0 ∧ t.mem = (StreamFree.ARM64.result (b-912) (invoke s (b+400) (frame s+48) 0 (disposeMem b s q)) q.cleanup) := by
  obtain ⟨t,piece,abi,foot,ok,mem⟩ := callDispose e test args
  have site := args
  have space := e.disposeSpace test u args
  have change : Stable (StreamFree.ARM64.owned u q.cleanup) u.mem t.mem := by
    obtain ⟨x,run,_,memory⟩ := StreamFree.ARM64.equal.reference _ _ _ piece.2.1
    have other : Piece b s q u x .dispose := ⟨args,piece.2.1,run⟩
    cases pieceUnique piece other
    rw [memory]
    exact StreamFree.ARM64.openStable piece.2.1
  have live : Live s t (b+400) := by
    obtain ⟨pc,env,keep⟩ := abi
    exact ⟨pc.trans site.ret,(congrArg State.status env).trans site.running,
      (congrArg State.sp env).trans site.sp,(keep 29 (by decide)).trans held.fp,
      env.trans held.env,fun j hj a b c => (keep j hj).trans (held.regs j hj a b c)⟩
  rw [site.mem] at change
  have child := widen change space
  have safe : Stable (Rest s q) (disposeMem b s q) t.mem := widen child (fun _ h => .inr h)
  exact ⟨t,piece,live,thenWrite st safe,ok,mem⟩

theorem afterDrop (e : CallBoundary b s q) (test : slot q = 0) (args : dropArgs b s u q)
    (held : Live s u (b-104592)) (st : Stable (Rest s q) (saved s) (dropMem b s q)) :
    ∃ t, Piece b s q u t .drop ∧ Live s t (b+420) ∧ Stable (Rest s q) (saved s) t.mem ∧
      ptr t = 0 ∧ t.mem = (HeapFree.ARM64.result (invoke s (b+420) (arg s+24) 0 (dropMem b s q)) q.unused) ∧ HeapFree.Outcome q.unused := by
  obtain ⟨t,piece,abi,foot,ok,mem,correctness⟩ := callDrop e test args
  have site := args
  have space := e.dropSpace test u args
  have change : Stable (HeapFree.ARM64.owned u q.unused) u.mem t.mem := by
    obtain ⟨x,run,_,memory,_⟩ := HeapFree.ARM64.equal.reference _ _ _ piece.2.1
    have other : Piece b s q u x .drop := ⟨args,piece.2.1,run⟩
    cases pieceUnique piece other
    rw [memory]
    exact HeapFree.ARM64.openStable piece.2.1
  have live : Live s t (b+420) := by
    obtain ⟨pc,env,keep⟩ := abi
    exact ⟨pc.trans site.ret,(congrArg State.status env).trans site.running,
      (congrArg State.sp env).trans site.sp,(keep 29 (by decide)).trans held.fp,
      env.trans held.env,fun j hj a b c => (keep j hj).trans (held.regs j hj a b c)⟩
  rw [site.mem] at change
  have child := widen change space
  have safe : Stable (Rest s q) (dropMem b s q) t.mem := widen child (fun _ h => .inr h)
  exact ⟨t,piece,live,thenWrite st safe,ok,mem,correctness⟩

end Libp2p.StreamOpen.ARM64
