import Proofs.StreamOpenX86_64Segments
import Models.StreamOpenX86_64Contract
import Proofs.StreamOpenWords
import Proofs.StreamNewX86_64Equal
import Proofs.StreamMsOutX86_64Equal
import Proofs.StreamProposeX86_64Equal
import Proofs.StreamFreeX86_64Equal
import Proofs.HeapFreeX86_64Equal

namespace Libp2p.StreamOpen.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

variable {r : Rights} {b : Word} {s t u : Cpu} {q : Request}

theorem pieceUnique {k : Block} {x : Cpu}
    (h : Piece r b s q x t k) (g : Piece r b s q x u k) : t = u := by
  cases k with
  | code => exact segment_unique h g rfl
  | alloc =>
    obtain ⟨_,_,_,det⟩ := StreamNew.X86_64.equal.termination _ _ _ _ h.2.1
    exact (det _ h.2.2).trans (det _ g.2.2).symm
  | greet =>
    obtain ⟨_,_,_,det⟩ := StreamMsOut.X86_64.equal.termination _ _ _ _ h.2.1
    exact (det _ h.2.2).trans (det _ g.2.2).symm
  | offer =>
    obtain ⟨_,_,_,det⟩ := StreamPropose.X86_64.equal.termination _ _ _ _ h.2.1
    exact (det _ h.2.2).trans (det _ g.2.2).symm
  | dispose =>
    obtain ⟨_,_,det,_⟩ := StreamFree.X86_64.equal.termination _ _ _ _ h.2.1
    exact (det _ h.2.2).trans (det _ g.2.2).symm
  | drop =>
    obtain ⟨_,_,_,_,det⟩ := HeapFree.X86_64.equal.termination _ _ _ _ h.2.1
    exact (det _ h.2.2).trans (det _ g.2.2).symm

theorem chainUnique {ks : List Block} {x : Cpu}
    (h : Chain r b s q x t ks) (g : Chain r b s q x u ks) : t = u := by
  induction ks generalizing x with
  | nil => exact Eq.trans (Eq.symm h) g
  | cons k ks ih =>
    obtain ⟨v,p,l⟩ := h
    obtain ⟨w,p',d⟩ := g
    cases pieceUnique p p'
    exact ih l d


theorem callAlloc (e : Boundary r b s q) (h : allocArgs b s u q) :
    ∃ t, Piece r b s q u t .alloc ∧ StreamNew.X86_64.Preserved u t ∧
      StreamNew.X86_64.Footprint u t (create q) ∧ t.regs.rax = 0 ∧
      t.mem = allocated b s q ∧ StreamNew.Outcome (create q) := by
  have en := e.allocEntry u h
  obtain ⟨t,run,ok,correctness,memory⟩ := StreamNew.X86_64.equal.reference _ _ _ _ en
  obtain ⟨x,runx,abi⟩ := StreamNew.X86_64.equal.abi _ _ _ _ en
  obtain ⟨y,runy,foot,_⟩ := StreamNew.X86_64.equal.memorySafety _ _ _ _ en
  have piece : Piece r b s q u t .alloc := ⟨h,en,run⟩
  have px : Piece r b s q u x .alloc := ⟨h,en,runx⟩
  have py : Piece r b s q u y .alloc := ⟨h,en,runy⟩
  cases pieceUnique piece px
  cases pieceUnique piece py
  refine ⟨t,piece,abi,foot,ok,?_,correctness⟩
  rw [memory]
  obtain ⟨h,third⟩ := h
  let v := invoke s (b+125) (frame s+64) (frame s+88) (allocMem b s q)
  have m : u.mem = v.mem := h.mem
  have p : ptr u = ptr v := h.state
  have key : arg u = arg v := h.input
  have st : u.regs.rsp = v.regs.rsp := h.sp
  have dest : out u = out v := third
  change StreamNew.X86_64.result (b-77872) u (create q) = StreamNew.X86_64.result (b-77872) v (create q)
  simp only [StreamNew.X86_64.result, StreamNew.X86_64.prepared, StreamNew.X86_64.fields, StreamNew.X86_64.saved, StreamNew.X86_64.link, StreamNew.X86_64.pair, StreamNew.X86_64.frame, StreamNew.X86_64.out, StreamNew.X86_64.ptr, StreamNew.X86_64.arg, m, p, key, st, dest]

theorem callGreet (e : Boundary r b s q) (test : slot q ≠ 0) (h : greetArgs b s u q) :
    ∃ t, Piece r b s q u t .greet ∧ StreamMsOut.X86_64.Preserved u t ∧
      StreamMsOut.X86_64.Footprint u t (hello q) ∧ t.regs.rax = StreamMsOut.status (hello q) ∧
      t.mem = offerMem b s q ∧ StreamMsOut.Correct (hello q) := by
  have en := e.greetEntry test u h
  obtain ⟨t,run,ok,memory,correctness⟩ := StreamMsOut.X86_64.equal.reference _ _ _ _ en
  obtain ⟨x,runx,abi⟩ := StreamMsOut.X86_64.equal.abi _ _ _ _ en
  obtain ⟨y,runy,foot⟩ := StreamMsOut.X86_64.equal.memorySafety _ _ _ _ en
  have piece : Piece r b s q u t .greet := ⟨h,en,run⟩
  have px : Piece r b s q u x .greet := ⟨h,en,runx⟩
  have py : Piece r b s q u y .greet := ⟨h,en,runy⟩
  cases pieceUnique piece px
  cases pieceUnique piece py
  refine ⟨t,piece,abi,foot,ok,?_,correctness⟩
  rw [memory]
  obtain ⟨h,third⟩ := h
  let v := invoke s (b+238) (frame s+64) (b-86456) (greetMem b s q)
  have m : u.mem = v.mem := h.mem
  have p : ptr u = ptr v := h.state
  have key : arg u = arg v := h.input
  have st : u.regs.rsp = v.regs.rsp := h.sp
  change StreamMsOut.X86_64.result (b-76256) u (hello q) = StreamMsOut.X86_64.result (b-76256) v (hello q)
  exact StreamPropose.X86_64.gossipResult _ _ _ _ m p st

theorem callOffer (e : Boundary r b s q) (test : ready q) (h : offerArgs b s u q) :
    ∃ t, Piece r b s q u t .offer ∧ StreamPropose.X86_64.Preserved u t ∧
      StreamPropose.X86_64.Footprint u t q.offer ∧ t.regs.rax = StreamPropose.status q.offer ∧
      t.mem = offered b s q ∧ StreamPropose.Correct q.offer := by
  have en := e.offerEntry test u h
  obtain ⟨t,run,ok,memory,correctness⟩ := StreamPropose.X86_64.equal.reference _ _ _ _ en
  obtain ⟨x,runx,abi⟩ := StreamPropose.X86_64.equal.abi _ _ _ _ en
  obtain ⟨y,runy,foot⟩ := StreamPropose.X86_64.equal.memorySafety _ _ _ _ en
  have piece : Piece r b s q u t .offer := ⟨h,en,run⟩
  have px : Piece r b s q u x .offer := ⟨h,en,runx⟩
  have py : Piece r b s q u y .offer := ⟨h,en,runy⟩
  cases pieceUnique piece px
  cases pieceUnique piece py
  refine ⟨t,piece,abi,foot,ok,?_,correctness⟩
  rw [memory]

  let v := invoke s (b+258) (frame s+64) 0 (offerMem b s q)
  have m : u.mem = v.mem := h.mem
  have p : ptr u = ptr v := h.state
  have key : arg u = arg v := h.input
  have st : u.regs.rsp = v.regs.rsp := h.sp
  change StreamPropose.X86_64.result (b-75728) u q.offer = StreamPropose.X86_64.result (b-75728) v q.offer
  unfold StreamPropose.X86_64.result
  split
  · apply StreamPropose.X86_64.gossipResult
    all_goals simp only [StreamPropose.X86_64.gsState, StreamPropose.X86_64.header, StreamPropose.X86_64.encoded, StreamPropose.X86_64.spill, StreamPropose.X86_64.pair, StreamPropose.X86_64.frame, StreamPropose.X86_64.ptr, StreamPropose.X86_64.slot, StreamMsOut.X86_64.ptr, m, st, p] <;> try rfl
  · apply StreamPropose.X86_64.appResult
    all_goals simp only [StreamPropose.X86_64.appState, StreamPropose.X86_64.application, StreamPropose.X86_64.pair, StreamPropose.X86_64.frame, StreamPropose.X86_64.ptr, StreamPropose.X86_64.slot, StreamMsProto.X86_64.ptr, m, st, p] <;> try rfl

theorem callDispose (e : Boundary r b s q) (test : release q) (h : disposeArgs b s u q) :
    ∃ t, Piece r b s q u t .dispose ∧ StreamFree.X86_64.Preserved u t ∧
      StreamFree.X86_64.Footprint u t q.cleanup ∧ t.regs.rax = 0 ∧
      t.mem = StreamFree.X86_64.result (b-928) (invoke s (b+534) (frame s+64) 0 (disposeMem b s q)) q.cleanup := by
  have en := e.disposeEntry test u h
  obtain ⟨t,run,ok,memory⟩ := StreamFree.X86_64.equal.reference _ _ _ _ en
  obtain ⟨x,runx,abi⟩ := StreamFree.X86_64.equal.abi _ _ _ _ en
  obtain ⟨y,runy,foot,_⟩ := StreamFree.X86_64.equal.memorySafety _ _ _ _ en
  have piece : Piece r b s q u t .dispose := ⟨h,en,run⟩
  have px : Piece r b s q u x .dispose := ⟨h,en,runx⟩
  have py : Piece r b s q u y .dispose := ⟨h,en,runy⟩
  cases pieceUnique piece px
  cases pieceUnique piece py
  refine ⟨t,piece,abi,foot,ok,?_⟩
  rw [memory]

  let v := invoke s (b+534) (frame s+64) 0 (disposeMem b s q)
  have m : u.mem = v.mem := h.mem
  have p : ptr u = ptr v := h.state
  have key : arg u = arg v := h.input
  have st : u.regs.rsp = v.regs.rsp := h.sp
  change StreamFree.X86_64.result (b-928) u q.cleanup = StreamFree.X86_64.result (b-928) v q.cleanup
  have mar : StreamFree.X86_64.marshal (b-928) u = StreamFree.X86_64.marshal (b-928) v := by
    funext mem off
    simp only [StreamFree.X86_64.marshal, StreamFree.X86_64.frame, st, StreamFree.X86_64.link]
  simp only [StreamFree.X86_64.result, mar, StreamFree.X86_64.spills, StreamFree.X86_64.saved, StreamFree.X86_64.link, StreamFree.X86_64.frame, StreamFree.X86_64.ptr, StreamFree.X86_64.arg, m, p, key, st]

theorem callDrop (e : Boundary r b s q) (test : slot q = 0) (h : dropArgs b s u q) :
    ∃ t, Piece r b s q u t .drop ∧ HeapFree.X86_64.Preserved u t ∧
      HeapFree.X86_64.Footprint u t q.unused ∧ t.regs.rax = 0 ∧
      t.mem = HeapFree.X86_64.result (invoke s (b+555) (arg s+24) 0 (dropMem b s q)) q.unused ∧ HeapFree.Outcome q.unused := by
  have en := e.dropEntry test u h
  obtain ⟨t,run,ok,correctness,memory⟩ := HeapFree.X86_64.equal.reference _ _ _ _ en
  obtain ⟨x,runx,abi⟩ := HeapFree.X86_64.equal.abi _ _ _ _ en
  obtain ⟨y,runy,foot,_⟩ := HeapFree.X86_64.equal.memorySafety _ _ _ _ en
  have piece : Piece r b s q u t .drop := ⟨h,en,run⟩
  have px : Piece r b s q u x .drop := ⟨h,en,runx⟩
  have py : Piece r b s q u y .drop := ⟨h,en,runy⟩
  cases pieceUnique piece px
  cases pieceUnique piece py
  refine ⟨t,piece,abi,foot,ok,?_,correctness⟩
  rw [memory]

  let v := invoke s (b+555) (arg s+24) 0 (dropMem b s q)
  have m : u.mem = v.mem := h.mem
  have p : ptr u = ptr v := h.state
  have key : arg u = arg v := h.input
  have st : u.regs.rsp = v.regs.rsp := h.sp
  change HeapFree.X86_64.result u q.unused = HeapFree.X86_64.result v q.unused
  simp only [HeapFree.X86_64.result, m, p, key, st]

end Libp2p.StreamOpen.X86_64
