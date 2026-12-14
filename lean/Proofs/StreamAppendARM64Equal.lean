import Proofs.StreamAppendARM64Suffix
import Proofs.StreamAppendARM64Concurrency

namespace Libp2p.StreamAppend.ARM64

open Arm64
open MplexHeader (Span subspan)
open VarintLength.ARM64 (StepsN ambient applyStateWrites patchState)

set_option linter.unusedSimpArgs false


theorem Retires.append {base : Word} {s t u : State} {left right : List Access}
    (before : Retires base left s t) (after : Retires base right t u) :
    Retires base (left ++ right) s u := by
  induction before with
  | done => exact after
  | next h _ ih => exact .next h (ih after)

theorem execute {base : Word} {i : Input} {s : State} (e : Entry base i s) :
    ∃ a b t, Run base i s t ∧ Completed base i s b t ∧ Prefix base i s a ∧ LinkReady base i s a b := by
  obtain ⟨a, first⟩ := runPrefix e
  obtain ⟨b, middle⟩ := branch e first
  obtain ⟨t, final⟩ := suffix e middle
  refine ⟨a,b,t,?_,final,first,middle⟩
  have run := first.run.append (middle.run.append final.run)
  cases empty : i.queue.isEmpty <;> simpa [Run, callTrace, route, prefixTrace, routeTrace, suffixTrace, empty] using run

theorem traceLength (base : Word) (i : Input) : (callTrace base i).length = 16 := by
  cases h : i.queue.isEmpty <;> simp [callTrace, route, h]

theorem codeSpan {base : Word} {i : Input} {e : Access} (member : e ∈ callTrace base i) {p : Word}
    (covered : Span e.1 4 p) : Span base 72 p := by
  obtain ⟨n, inRoute, rfl⟩ := List.mem_map.mp member
  have bound : n < 18 := by
    cases h : i.queue.isEmpty <;> simp [route, h] at inRoute <;> omega
  exact subspan (offset := 4 * n) (by omega) covered

theorem protectedEvent {base : Word} {i : Input} {s : State} (e : Entry base i s)
    {event : Access} (inTrace : event ∈ callTrace base i) {p : Word} (far : ¬ frame base i s p) :
    PeerSafe event p := by
  refine ⟨fun span => far (.inl (codeSpan inTrace span)), ?_⟩
  intro a n w seen cover
  obtain ⟨j, bound, eq⟩ := cover
  apply far
  let k : Fin n := ⟨j, bound⟩
  obtain ⟨site, _, rfl⟩ := List.mem_map.mp inTrace
  have access := readsSpan e.wellFormed site a n w seen k
  change p = address a k at eq
  rw [← eq] at access
  cases w
  · exact access.elim (fun x => .inr (.inr (.inl x))) (fun x => .inr (.inl x))
  · obtain ⟨word, allowed, x, hx, addr⟩ := access
    exact .inr (.inl (addr ▸ writeSpan e.wellFormed allowed ⟨x,hx⟩))

theorem peerLeaves (s : State) (writes : List PeerWrite) (a : Word)
    (separate : ∀ w ∈ writes, w.1 ≠ a) :
    (applyStateWrites s writes).mem.cells a = s.mem.cells a := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (applyStateWrites (patchState s w.1 w.2) rest).mem.cells a = _
    rw [ih _ (fun x member => separate x (List.mem_cons_of_mem _ member))]
    simp [patchState, State.setMem, Memory.write8, Ne.symm (separate w List.mem_cons_self)]

theorem deterministic (base : Word) {n : Nat} {s a b : State}
    (one : StepsN (program base) n s a) (two : StepsN (program base) n s b) : a = b := by
  induction one generalizing b with
  | refl => cases two; rfl
  | step first rest ih =>
    cases two with
    | step other next =>
      have noHooks (p : Word) : (program base).externAt? p = none := rfl
      have same : _ = _ := show _ from
        (show ∀ {s a b : State}, Step (program base) s a → Step (program base) s b → a = b from
          fun a b => by cases a <;> cases b <;> simp_all [noHooks]) first other
      cases same
      exact ih next

theorem updatedLink_agrees {i j : Input} (h : Public i j) : updatedLink i = updatedLink j := by
  obtain ⟨state,_,stream,_,isEmpty,tail⟩ := h
  cases a : i.queue.getLast? <;> cases b : j.queue.getLast?
  · simp [updatedLink, a, b, Input.slot, state, stream]
  · have hi := List.getLast?_eq_none_iff.mp a
    simp [hi] at isEmpty
    have hj : j.queue = [] := by simpa using isEmpty.symm
    simp [hj] at b
  · have hj := List.getLast?_eq_none_iff.mp b
    simp [hj] at isEmpty
    have hi : i.queue = [] := by simpa using isEmpty
    simp [hi] at a
  · simp [last, a, b] at tail
    simp [updatedLink, a, b, state, tail]

theorem trace_agrees (base : Word) {i j : Input} (h : Public i j) :
    callTrace base i = callTrace base j := by
  have link := updatedLink_agrees h
  obtain ⟨state,query,stream,incoming,empty,_⟩ := h
  have paths : route i = route j := by simp [route, empty]
  unfold callTrace
  rw [paths]
  apply List.map_congr_left
  intro n member
  have bound : n < 18 := by
    cases e : j.queue.isEmpty <;> simp [route,e] at member <;> omega
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [eventAt,data,tailWord,countWord,chunkLength,Input.slot,state,query,stream,incoming,link]

theorem equal : Discv5.Baseline.Equal requirements where
  reference := by
    intro base i s e
    obtain ⟨_,_,t,run,result,_,_⟩ := execute e
    refine ⟨t,run,result.result,result.memory,?_,?_,?_,?_,(preservesOwnership i e.wellFormed).1,
      (preservesOwnership i e.wellFormed).2⟩
    · rw [result.memory]
      exact linksAfter i e.wellFormed s.mem e.words
    · rw [result.memory]
      exact headAfter i e.wellFormed s.mem e.words
    · rw [result.memory]
      exact tailAfter i e.wellFormed s.mem
    · rw [result.memory]
      exact countAfter i s.mem
  abi := by
    intro base i s e
    obtain ⟨_,_,t,run,result,_,_⟩ := execute e
    exact ⟨t,run,result.pc,result.stack,result.live,result.registers⟩
  memorySafety := by
    intro base i s e
    obtain ⟨_,_,t,run,result,_,_⟩ := execute e
    refine ⟨t,run,?_,?_,?_⟩
    · intro a far
      rw [result.memory]
      exact foldWordFrame s.mem (writes i) a (fun w mem hit => far ⟨w,mem,hit⟩)
    · intro a
      rw [result.memory]
      exact foldWordPerm s.mem (writes i) a
    · intro event trace a n w hit j
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp trace
      exact readsSpan e.wellFormed k a n w hit j
  termination := by
    intro base i s e
    obtain ⟨_,_,t,run,result,_,_⟩ := execute e
    have steps := run.toSteps
    rw [traceLength] at steps
    refine ⟨t,run,steps,fun u other => deterministic base other steps,result.pc,?_⟩
    intro event seen stop
    exact e.returnOutside (codeSpan seen ⟨0,by decide,by simp [stop]⟩)
  concurrency := by
    intro base i s e slots length allowed
    obtain ⟨_,_,t,run,result,_,_⟩ := execute e
    refine ⟨t,run,result.memory,run.schedule slots length
      (fun w used _ trace => protectedEvent e trace (allowed w used).2),?_⟩
    intro a state
    rw [← result.memory]
    exact peerLeaves t slots.flatten a (fun w used eq => (allowed w used).2 (.inr (.inl (eq.symm ▸ state))))
  publicTrace := by
    intro base i j s t e f pub _
    obtain ⟨_,_,u,h,_,_,_⟩ := execute e
    obtain ⟨_,_,v,k,_,_,_⟩ := execute f
    exact ⟨u,v,h,k,trace_agrees base pub⟩
  disclosure := by
    intro base i s e
    obtain ⟨_,_,t,run,result,_,_⟩ := execute e
    exact ⟨t,run,result.result,result.memory,result.ambientEq⟩
  timing := by
    refine ⟨by decide +kernel,?_⟩
    intro base i s e
    obtain ⟨_,_,t,run,_,_,_⟩ := execute e
    exact ⟨t,run,traceLength base i ▸ run.toSteps⟩
  effects := by
    intro base i s e
    obtain ⟨_,_,t,run,result,_,_⟩ := execute e
    exact ⟨t,run,result.ambientEq,result.trace⟩

end Libp2p.StreamAppend.ARM64
