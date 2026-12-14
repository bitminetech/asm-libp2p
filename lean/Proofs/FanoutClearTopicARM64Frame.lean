import Proofs.FanoutClearTopicARM64Outcome

namespace Libp2p.FanoutClearTopic.ARM64

open Arm64
open MplexHeader (Span)
open VarintLength.ARM64 (ambient write8_perm)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

theorem finalRegisters {base : Addr} {s t : State} (h : Header base s t (input s).peers) :
    ∀ i : BitVec 5, i ∉ [0,1,2,3,4,9] →
      (finished base s t).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  intro i outside
  by_cases r19 : i = 19#5
  · subst i; rfl
  by_cases r20 : i = 20#5
  · subst i; rfl
  by_cases r21 : i = 21#5
  · subst i; rfl
  by_cases r22 : i = 22#5
  · subst i; rfl
  by_cases r29 : i = 29#5
  · subst i; rfl
  by_cases r30 : i = 30#5
  · subst i; rfl
  have not0 : i ≠ 0#5 := fun eq => outside (by simp [eq])
  have not9 : i ≠ 9#5 := fun eq => outside (by simp [eq])
  have keep : i ∉ [0,1,2,3,4,9,19,20,21,22,29,30] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside ⊢
    exact ⟨outside.1, outside.2.1, outside.2.2.1, outside.2.2.2.1, outside.2.2.2.2.1,
      outside.2.2.2.2.2, r19,r20,r21,r22,r29,r30⟩
  simpa [finished, restoredFrame, restoredState, restoredPeer, success, leaving,
    compared, countLoaded, State.setPC, State.setPState, State.writeReg64, State.writeReg, State.readReg64,
    State.readReg, RegFile.read, RegFile.write, r19, r20, r21, r22, r29, r30, not0, not9] using
    h.registers i keep

private theorem sameAmbient (s t : State) (sp : t.sp = s.sp)
    (same : loopAmbient t = loopAmbient s) : ambient t = ambient s := by
  have projected := congrArg (fun u : State => { u with sp := s.sp }) same
  simpa only [loopAmbient, ambient, sp] using projected

theorem finalAmbient {base : Addr} {s t : State} (h : Header base s t (input s).peers) :
    ambient (finished base s t) = ambient s := by
  exact sameAmbient s (finished base s t) rfl h.ambient

private theorem wordPerm (m : Memory) (a p v : Addr) :
    (m.write64 p v).perm a = m.perm a := by simp only [Memory.write64, write8_perm]

private theorem listPerm (m : Memory) (ws : List (Addr × Addr)) (a : Addr) :
    (writeWords m ws).perm a = m.perm a := by
  induction ws generalizing m with
  | nil => rfl
  | cons w rest ih =>
    change (writeWords (m.write64 w.1 w.2) rest).perm a = _
    rw [ih, wordPerm]

theorem finalPerm {base : Addr} {s t : State} (h : Header base s t (input s).peers) :
    ∀ a, (finished base s t).mem.perm a = s.mem.perm a := by
  intro a
  change t.mem.perm a = _
  rw [h.memory]
  unfold activeMemory
  split <;> simp only [wordPerm, listPerm, spilled]

theorem finalUntouched {base : Addr} {s t : State}
    (h : Header base s t (input s).peers) {a : Addr}
    (away : ¬ Span (frame s) 80 a)
    (different : ∀ w ∈ stateWrites s (input s).peers, ¬ Span w.1 8 a) :
    (finished base s t).mem.cells a = s.mem.cells a := by
  have point : Span a 1 a := ⟨0, by decide, by simp⟩
  have eq (p : Addr) (q : Span a 1 p) : p = a := by
    obtain ⟨j, small, addr⟩ := q
    have z : j = 0 := by omega
    simpa [z] using addr
  have final := finalMemoryOutside h (p := a) (n := 1)
    (fun p inPoint inFrame => away (eq p inPoint ▸ inFrame))
  have expected := words_agree s.mem (stateWrites s (input s).peers)
    (p := a) (n := 1) (fun w inList p inPoint inWrite =>
      different w inList (eq p inPoint ▸ inWrite))
  exact (final a point).trans (expected a point)

theorem Step.startsAt {base : Addr} {s t : State} {ev : Access} (step : Step base s t ev) :
    ev.1 = s.pc := by
  cases step with
  | wrapper => rfl
  | peerTopic atLeaf nested => cases nested; rfl

theorem Step.deterministic {base : Addr} {initial s a b : State} {ev ev' : Access}
    (entry : Entry base initial) (left : Step base s a ev) (right : Step base s b ev') : a = b := by
  have starts := left.startsAt
  have starts' := right.startsAt
  have excluded {i : Fin 33} (eq : s.pc = site base i) {pt : Addr}
      (leafPC : pt = s.pc) (nested : Span (leaf base) 36 pt) : False := by
    apply entry.wrapperLeaf pt _ nested
    exact ⟨4*i.val, by have := i.isLt; omega, leafPC.trans eq⟩
  cases left with
  | wrapper i live loc fetch grants =>
    cases right with
    | wrapper j _ _ loaded _ =>
      rw [fetch] at loaded
      rw [Option.some.inj loaded]
    | peerTopic atLeaf _ =>
      exact False.elim (excluded loc starts' atLeaf)
  | peerTopic atLeaf inner =>
    cases right with
    | wrapper i _ loc _ _ => exact False.elim (excluded loc starts atLeaf)
    | peerTopic _ other =>
      cases inner with
      | exec _ fetched _ _ =>
        cases other with
        | exec _ loaded _ _ =>
          rw [fetched] at loaded
          rw [Option.some.inj loaded]

theorem Retires.deterministic {base : Addr} {initial s a b : State} {events : List Access}
    (entry : Entry base initial) (left : Retires base events s a) (right : Retires base events s b) :
    a = b := by
  induction left generalizing b with
  | done => cases right; rfl
  | next step _ ih =>
    cases right with
    | next edge tail =>
      have same := step.deterministic entry edge
      cases same
      exact ih tail

end Libp2p.FanoutClearTopic.ARM64
