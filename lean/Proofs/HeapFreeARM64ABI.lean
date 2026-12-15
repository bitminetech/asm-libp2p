import Proofs.HeapFreeARM64Memory
import Models.HeapFreeARM64Path

namespace Libp2p.HeapFree.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable)
open VarintLength.ARM64 (ambient)
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {k : Block} {r : Chain} {m n : Memory}
theorem ofGrant (s : State) (i : Fin 57) (h : grant s instructions[i.val]) :
    allowed s i.val := by
  obtain ⟨i,hi⟩ := i
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Fin.val_mk, instructions, List.getElem_cons_zero, List.getElem_cons_succ] at *
  all_goals simp [allowed,grant,PeerRelease.ARM64.permitted,instructions,address,r64,evalAddrMode,
    State.readReg64,BitVec.sub_eq_add_neg,BitVec.add_assoc] at h ⊢
  all_goals exact h

theorem segment_unique {b : Word} {s t u : State} {xs ys : List Observation}
    (h : Segment b s xs t) (g : Segment b s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | stop => cases g <;> simp_all
  | step i pc live fetch grant rest ih =>
    cases g with
    | stop => simp at len
    | step j _ _ fetch' _ rest' =>
      have same := Option.some.inj (fetch.symm.trans fetch')
      rw [← same] at rest'
      exact ih rest' (Nat.succ.inj len)


def StableABI (s t : State) :=
  ambient t = ambient s ∧
  ∀ j : BitVec 5, 16 ≤ j.toNat → t.readReg64 (.gpr j) = s.readReg64 (.gpr j)

theorem stableScalar (b : Word) (s : State) (i : Fin 57) : StableABI s (scalar b s i.val) := by
  obtain ⟨i,hi⟩ := i
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

  all_goals simp only [Fin.val_mk,scalar]
  all_goals try split
  all_goals refine ⟨rfl,?_⟩
  all_goals
    intro j hj
    have small (k : BitVec 5) (h : k.toNat < 16) : j ≠ k := by intro eq; subst j; omega
    simp [State.setPC,State.setPState,State.setMem,State.writeReg64,RegFile.write,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x13,
      small 0#5 (by decide), small 1#5 (by decide), small 2#5 (by decide), small 3#5 (by decide), small 4#5 (by decide), small 5#5 (by decide), small 6#5 (by decide), small 7#5 (by decide), small 8#5 (by decide), small 9#5 (by decide), small 10#5 (by decide), small 11#5 (by decide), small 12#5 (by decide), small 13#5 (by decide)]

theorem stableABI {es} (seg : Segment b s es t) : StableABI s t := by
  induction seg with
  | stop => exact ⟨rfl,fun _ _ => rfl⟩
  | @step s t es i pc _ _ permit _ ih =>
    have step : (program b).evalInst instructions[i.val] s = scalar b s i.val :=
      evalScalar b s i pc (ofGrant _ _ permit)
    rw [step] at ih
    have same := stableScalar b s i
    exact ⟨ih.1.trans same.1,fun j hj => (ih.2 j hj).trans (same.2 j hj)⟩

theorem walkBound (b p : Word) (q : Request) (r : Chain) :
    (walk b p q r).length ≤ 26*r.depth+19 := by
  induction r with
  | stop k =>
    rw [walk]
    split <;> cases hn : q.first k.order <;> simp [top,probe,prepend,attach,hn,Chain.depth]
  | join k rest ih =>
    cases hp : q.prev k.buddy <;> cases hn : q.next k.buddy <;>
      simp [walk,top,probe,detach,adjust,promote,hp,hn,Chain.depth] <;> omega

theorem bound (e : CallBoundary b s q) : (events b s q).length ≤ 922 := by
  cases eq : q.block with
  | none => simp [events,path,eq,enter,leave]
  | some k =>
    have := stepsBound (maximal q k) (e.valid.layout _ eq) e.valid
    have := walkBound b (ptr s) q (chain q k)
    simp [events,path,eq,enter,prepare,leave]
    omega

end Libp2p.HeapFree.ARM64
