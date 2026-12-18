import Proofs.StreamOpenARM64Segments
import Models.StreamOpenARM64Contract
import Proofs.StreamOpenWords
import Proofs.StreamNewARM64Equal
import Proofs.StreamMsOutARM64Equal
import Proofs.StreamProposeARM64Equal
import Proofs.StreamFreeARM64Equal
import Proofs.HeapFreeARM64Equal

namespace Libp2p.StreamOpen.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

variable {b : Word} {s t u : State} {q : Request}

theorem pieceUnique {k : Block} {x : State}
    (h : Piece b s q x t k) (g : Piece b s q x u k) : t = u := by
  cases k with
  | code => exact segment_unique h g rfl
  | alloc =>
    obtain ⟨_,_,_,det⟩ := StreamNew.ARM64.equal.termination _ _ _ h.2.1
    exact (det _ h.2.2).trans (det _ g.2.2).symm
  | greet =>
    obtain ⟨_,_,_,det⟩ := StreamMsOut.ARM64.equal.termination _ _ _ h.2.1
    exact (det _ h.2.2).trans (det _ g.2.2).symm
  | offer =>
    obtain ⟨_,_,_,det⟩ := StreamPropose.ARM64.equal.termination _ _ _ h.2.1
    exact (det _ h.2.2).trans (det _ g.2.2).symm
  | dispose =>
    obtain ⟨_,_,det,_⟩ := StreamFree.ARM64.equal.termination _ _ _ h.2.1
    exact (det _ h.2.2).trans (det _ g.2.2).symm
  | drop =>
    obtain ⟨_,_,_,_,det⟩ := HeapFree.ARM64.equal.termination _ _ _ h.2.1
    exact (det _ h.2.2).trans (det _ g.2.2).symm

theorem chainUnique {ks : List Block} {x : State}
    (h : Chain b s q x t ks) (g : Chain b s q x u ks) : t = u := by
  induction ks generalizing x with
  | nil => exact Eq.trans (Eq.symm h) g
  | cons k ks ih =>
    obtain ⟨v,p,l⟩ := h
    obtain ⟨w,p',d⟩ := g
    cases pieceUnique p p'
    exact ih l d


theorem callAlloc (e : CallBoundary b s q) (h : allocArgs b s u q) :
    ∃ t, Piece b s q u t .alloc ∧ StreamNew.ARM64.Preserved u t ∧
      StreamNew.ARM64.Footprint u t (create q) ∧ ptr t = 0 ∧
      t.mem = allocated b s q ∧ StreamNew.Outcome (create q) := by
  have en := e.allocEntry u h
  obtain ⟨t,run,ok,correctness,memory⟩ := StreamNew.ARM64.equal.reference _ _ _ en
  obtain ⟨x,runx,abi⟩ := StreamNew.ARM64.equal.abi _ _ _ en
  obtain ⟨y,runy,foot,_⟩ := StreamNew.ARM64.equal.memorySafety _ _ _ en
  have piece : Piece b s q u t .alloc := ⟨h,en,run⟩
  have px : Piece b s q u x .alloc := ⟨h,en,runx⟩
  have py : Piece b s q u y .alloc := ⟨h,en,runy⟩
  cases pieceUnique piece px
  cases pieceUnique piece py
  refine ⟨t,piece,abi,foot,ok,?_,correctness⟩
  rw [memory]
  obtain ⟨h,third⟩ := h
  let v := invoke s (b+100) (frame s+48) (frame s+72) (allocMem b s q)
  have m : u.mem = v.mem := h.mem
  have p : ptr u = ptr v := h.state
  have key : arg u = arg v := h.input
  have st : u.sp = v.sp := h.sp
  have fp : u.readReg64 .x29 = v.readReg64 .x29 := h.fp
  have lr : u.readReg64 .lr = v.readReg64 .lr := h.ret
  have dest : out u = out v := third
  change StreamNew.ARM64.result u (create q) = StreamNew.ARM64.result v (create q)
  simp only [StreamNew.ARM64.result, StreamNew.ARM64.prepared, StreamNew.ARM64.fields, StreamNew.ARM64.saved, StreamNew.ARM64.inputs, StreamNew.ARM64.pair, StreamNew.ARM64.frame, StreamNew.ARM64.out, StreamNew.ARM64.ptr, StreamNew.ARM64.arg, m, p, key, st, fp, lr, dest]

theorem callGreet (e : CallBoundary b s q) (test : slot q ≠ 0) (h : greetArgs b s u q) :
    ∃ t, Piece b s q u t .greet ∧ StreamMsOut.ARM64.Preserved u t ∧
      StreamMsOut.ARM64.Footprint u t (hello q) ∧ ptr t = StreamMsOut.status (hello q) ∧
      t.mem = offerMem b s q ∧ StreamMsOut.Correct (hello q) := by
  have en := e.greetEntry test u h
  obtain ⟨t,run,ok,memory,correctness⟩ := StreamMsOut.ARM64.equal.reference _ _ _ en
  obtain ⟨x,runx,abi⟩ := StreamMsOut.ARM64.equal.abi _ _ _ en
  obtain ⟨y,runy,foot⟩ := StreamMsOut.ARM64.equal.memorySafety _ _ _ en
  have piece : Piece b s q u t .greet := ⟨h,en,run⟩
  have px : Piece b s q u x .greet := ⟨h,en,runx⟩
  have py : Piece b s q u y .greet := ⟨h,en,runy⟩
  cases pieceUnique piece px
  cases pieceUnique piece py
  refine ⟨t,piece,abi,foot,ok,?_,correctness⟩
  rw [memory]
  obtain ⟨h,third⟩ := h
  let v := invoke s (b+184) (frame s+48) (b-80792) (greetMem b s q)
  have m : u.mem = v.mem := h.mem
  have p : ptr u = ptr v := h.state
  have key : arg u = arg v := h.input
  have st : u.sp = v.sp := h.sp
  have fp : u.readReg64 .x29 = v.readReg64 .x29 := h.fp
  have lr : u.readReg64 .lr = v.readReg64 .lr := h.ret
  change StreamMsOut.ARM64.result (b-70608) u (hello q) = StreamMsOut.ARM64.result (b-70608) v (hello q)
  exact StreamPropose.ARM64.gossipResult _ _ _ _ m p st fp lr

theorem callOffer (e : CallBoundary b s q) (test : ready q) (h : offerArgs b s u q) :
    ∃ t, Piece b s q u t .offer ∧ StreamPropose.ARM64.Preserved u t ∧
      StreamPropose.ARM64.Footprint u t q.offer ∧ ptr t = StreamPropose.status q.offer ∧
      t.mem = offered b s q ∧ StreamPropose.Correct q.offer := by
  have en := e.offerEntry test u h
  obtain ⟨t,run,ok,memory,correctness⟩ := StreamPropose.ARM64.equal.reference _ _ _ en
  obtain ⟨x,runx,abi⟩ := StreamPropose.ARM64.equal.abi _ _ _ en
  obtain ⟨y,runy,foot⟩ := StreamPropose.ARM64.equal.memorySafety _ _ _ en
  have piece : Piece b s q u t .offer := ⟨h,en,run⟩
  have px : Piece b s q u x .offer := ⟨h,en,runx⟩
  have py : Piece b s q u y .offer := ⟨h,en,runy⟩
  cases pieceUnique piece px
  cases pieceUnique piece py
  refine ⟨t,piece,abi,foot,ok,?_,correctness⟩
  rw [memory]

  let v := invoke s (b+200) (frame s+48) 0 (offerMem b s q)
  have m : u.mem = v.mem := h.mem
  have p : ptr u = ptr v := h.state
  have key : arg u = arg v := h.input
  have st : u.sp = v.sp := h.sp
  have fp : u.readReg64 .x29 = v.readReg64 .x29 := h.fp
  have lr : u.readReg64 .lr = v.readReg64 .lr := h.ret
  change StreamPropose.ARM64.result (b-71056) u q.offer = StreamPropose.ARM64.result (b-71056) v q.offer
  unfold StreamPropose.ARM64.result
  split
  · apply StreamPropose.ARM64.gossipResult
    all_goals simp only [StreamPropose.ARM64.gsState, StreamPropose.ARM64.header, StreamPropose.ARM64.encoded, StreamPropose.ARM64.spill, StreamPropose.ARM64.pair, StreamPropose.ARM64.frame, StreamPropose.ARM64.ptr, StreamPropose.ARM64.saved, StreamMsOut.ARM64.ptr, m, st, p, fp, lr] <;> first | rfl | exact p
  · apply StreamPropose.ARM64.appResult
    all_goals simp only [StreamPropose.ARM64.appState, StreamPropose.ARM64.application, StreamPropose.ARM64.pair, StreamPropose.ARM64.frame, StreamPropose.ARM64.ptr, StreamPropose.ARM64.saved, StreamMsProto.ARM64.ptr, m, st, p, fp, lr] <;> first | rfl | exact p

theorem callDispose (e : CallBoundary b s q) (test : release q) (h : disposeArgs b s u q) :
    ∃ t, Piece b s q u t .dispose ∧ StreamFree.ARM64.Preserved u t ∧
      StreamFree.ARM64.Footprint u t q.cleanup ∧ ptr t = 0 ∧
      t.mem = StreamFree.ARM64.result (b-912) (invoke s (b+400) (frame s+48) 0 (disposeMem b s q)) q.cleanup := by
  have en := e.disposeEntry test u h
  obtain ⟨t,run,ok,memory⟩ := StreamFree.ARM64.equal.reference _ _ _ en
  obtain ⟨x,runx,abi⟩ := StreamFree.ARM64.equal.abi _ _ _ en
  obtain ⟨y,runy,foot,_⟩ := StreamFree.ARM64.equal.memorySafety _ _ _ en
  have piece : Piece b s q u t .dispose := ⟨h,en,run⟩
  have px : Piece b s q u x .dispose := ⟨h,en,runx⟩
  have py : Piece b s q u y .dispose := ⟨h,en,runy⟩
  cases pieceUnique piece px
  cases pieceUnique piece py
  refine ⟨t,piece,abi,foot,ok,?_⟩
  rw [memory]

  let v := invoke s (b+400) (frame s+48) 0 (disposeMem b s q)
  have m : u.mem = v.mem := h.mem
  have p : ptr u = ptr v := h.state
  have key : arg u = arg v := h.input
  have st : u.sp = v.sp := h.sp
  have fp : u.readReg64 .x29 = v.readReg64 .x29 := h.fp
  have lr : u.readReg64 .lr = v.readReg64 .lr := h.ret
  change StreamFree.ARM64.result (b-912) u q.cleanup = StreamFree.ARM64.result (b-912) v q.cleanup
  have mar : StreamFree.ARM64.marshal u = StreamFree.ARM64.marshal v := by
    funext mem off
    simp only [StreamFree.ARM64.marshal, StreamFree.ARM64.frame, st]
  simp only [StreamFree.ARM64.result, mar, StreamFree.ARM64.spills, StreamFree.ARM64.saved, StreamFree.ARM64.pair, StreamFree.ARM64.frame, StreamFree.ARM64.ptr, StreamFree.ARM64.arg, m, p, key, st, fp, lr]

theorem callDrop (e : CallBoundary b s q) (test : slot q = 0) (h : dropArgs b s u q) :
    ∃ t, Piece b s q u t .drop ∧ HeapFree.ARM64.Preserved u t ∧
      HeapFree.ARM64.Footprint u t q.unused ∧ ptr t = 0 ∧
      t.mem = HeapFree.ARM64.result (invoke s (b+420) (arg s+24) 0 (dropMem b s q)) q.unused ∧ HeapFree.Outcome q.unused := by
  have en := e.dropEntry test u h
  obtain ⟨t,run,ok,memory,correctness⟩ := HeapFree.ARM64.equal.reference _ _ _ en
  obtain ⟨x,runx,abi⟩ := HeapFree.ARM64.equal.abi _ _ _ en
  obtain ⟨y,runy,foot,_⟩ := HeapFree.ARM64.equal.memorySafety _ _ _ en
  have piece : Piece b s q u t .drop := ⟨h,en,run⟩
  have px : Piece b s q u x .drop := ⟨h,en,runx⟩
  have py : Piece b s q u y .drop := ⟨h,en,runy⟩
  cases pieceUnique piece px
  cases pieceUnique piece py
  refine ⟨t,piece,abi,foot,ok,?_,correctness⟩
  rw [memory]

  let v := invoke s (b+420) (arg s+24) 0 (dropMem b s q)
  have m : u.mem = v.mem := h.mem
  have p : ptr u = ptr v := h.state
  have key : arg u = arg v := h.input
  have st : u.sp = v.sp := h.sp
  have fp : u.readReg64 .x29 = v.readReg64 .x29 := h.fp
  have lr : u.readReg64 .lr = v.readReg64 .lr := h.ret
  change HeapFree.ARM64.result u q.unused = HeapFree.ARM64.result v q.unused
  simp only [HeapFree.ARM64.result, HeapFree.ARM64.ptr, m, p, key, st, fp, lr]

end Libp2p.StreamOpen.ARM64
