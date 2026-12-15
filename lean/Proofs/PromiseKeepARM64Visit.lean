import Proofs.PromiseKeepARM64Bytes
import Requirements.PromiseKeepARM64Equal

namespace Libp2p.PromiseKeep.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags)
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
set_option linter.unusedSimpArgs false

theorem vacant {b : Word} {s t : State} {q : Request} {m : Memory} {p : Word} {n : Nat} {e : Entry} {idx : Nat}
    (entry : CallBoundary b s q) (r : Ready b s q m)
    (inv : Invariant b s t p (n+1) q m 12) (bound : n+1 ≤ capacity) (u : Unseen s m idx)
    (atRow : p = record (s.readReg64 .x1) idx) (lt : idx < capacity)
    (peer : s.mem.read64 p = e.peer) (active : e.peer = free) :
    let route := visitSites q.count .vacant
    Located b t route ∧ observePath t route = visitTrace b (s.readReg64 .x0) p q.count .vacant ∧
    Invariant b s (roll t route) (p+56) n q m 12 := by
  have nonzero := remaining bound
  obtain ⟨same0,grant0⟩ := u.readRow entry atRow lt
  have value0 := same0.trans peer
  refine ⟨?_,?_,?_⟩
  all_goals try apply Invariant.mk
  all_goals simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, MemWidth.bytes, flags_adv, compare_z, show t.readReg64 .xzr = 0#64 from rfl,
      inv.pc, inv.live, inv.input, inv.output, inv.link, inv.count, inv.none, inv.same, inv.len,
      r.code, BitVec.add_assoc, visitSites, visitTrace, finishSites, finishTrace, nonzero, value0, grant0, active]
  all_goals exact decrease n

theorem other {b : Word} {s t : State} {q : Request} {m : Memory} {p : Word} {n : Nat} {e : Entry} {idx : Nat}
    (entry : CallBoundary b s q) (r : Ready b s q m)
    (inv : Invariant b s t p (n+1) q m 12) (bound : n+1 ≤ capacity) (u : Unseen s m idx)
    (atRow : p = record (s.readReg64 .x1) idx) (lt : idx < capacity)
    (peer : s.mem.read64 p = e.peer) (active : e.peer ≠ free)
    (length : s.mem.read64 (p+16) = e.length) (len : e.length ≠ size q) :
    let route := visitSites q.count .other
    Located b t route ∧ observePath t route = visitTrace b (s.readReg64 .x0) p q.count .other ∧
    Invariant b s (roll t route) (p+56) n q m 12 := by
  have nonzero := remaining bound
  obtain ⟨same0,grant0⟩ := u.readRow entry atRow lt
  have value0 := same0.trans peer
  obtain ⟨same1,grant1⟩ := u.readLength entry atRow lt
  have value1 := same1.trans length
  simp at value1 grant1
  refine ⟨?_,?_,?_⟩
  all_goals try apply Invariant.mk
  all_goals simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, MemWidth.bytes, flags_adv, compare_z, show t.readReg64 .xzr = 0#64 from rfl,
      inv.pc, inv.live, inv.input, inv.output, inv.link, inv.count, inv.none, inv.same, inv.len,
      r.code, BitVec.add_assoc, visitSites, visitTrace, finishSites, finishTrace, nonzero, value0, grant0, active, value1, grant1, len]
  all_goals exact decrease n

theorem beginID {b : Word} {s t : State} {q : Request} {m : Memory} {p : Word} {n : Nat} {e : Entry} {idx : Nat}
    (entry : CallBoundary b s q) (r : Ready b s q m)
    (inv : Invariant b s t p (n+1) q m 12) (bound : n+1 ≤ capacity) (u : Unseen s m idx)
    (atRow : p = record (s.readReg64 .x1) idx) (lt : idx < capacity)
    (peer : s.mem.read64 p = e.peer) (active : e.peer ≠ free)
    (length : s.mem.read64 (p+16) = e.length) (len : e.length = size q) :
    let route := [3, 4, 5, 6, 7] ++ [8, 9, 10] ++ [11, 12]
    Located b t route ∧ observePath t route = [((b + 12), []), ((b + 16), []), ((b + 20), [.read p 8]), ((b + 24), []), ((b + 28), [])] ++ [((b + 32), [.read (p + 16) 8]), ((b + 36), []), ((b + 40), [])] ++ [((b + 44), []), ((b + 48), [])] ∧
    BytesAt b s (roll t route) p (n+1) q m e 0 52 := by
  have nonzero := remaining bound
  obtain ⟨same0,grant0⟩ := u.readRow entry atRow lt
  have value0 := same0.trans peer
  obtain ⟨same1,grant1⟩ := u.readLength entry atRow lt
  have value1 := same1.trans length
  simp at value1 grant1
  refine ⟨?_,?_,?_⟩
  all_goals try apply BytesAt.mk
  all_goals simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, MemWidth.bytes, flags_adv, compare_z, show t.readReg64 .xzr = 0#64 from rfl,
      inv.pc, inv.live, inv.input, inv.output, inv.link, inv.count, inv.none, inv.same, inv.len,
      r.code, BitVec.add_assoc, visitSites, visitTrace, finishSites, finishTrace, nonzero, value0, grant0, active, value1, grant1, len, show delta q e 0 = 0#64 from rfl]

theorem matched {b : Word} {s t : State} {q : Request} {m : Memory} {p : Word} {n : Nat} {e : Entry}
    (entry : CallBoundary b s q) (r : Ready b s q m)
    (inv : BytesAt b s t p (n+1) q m e q.count 92) (inside : InTable (s.readReg64 .x1) p)
    (test : delta q e q.count = 0#64) :
    let route := finishSites true
    Located b t route ∧ observePath t route = finishTrace b p true ∧
    Invariant b s (roll t route) (p+56) n q (Memory.write64 m p free) 12 := by
  have marked := (r.mark entry inside).code
  have grant := (r.grants p 8).trans (entry.write p inside)
  refine ⟨?_,?_,?_⟩
  all_goals try apply Invariant.mk
  all_goals simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, MemWidth.bytes, flags_adv, compare_z, show t.readReg64 .xzr = 0#64 from rfl,
      inv.pc, inv.live, inv.input, inv.output, inv.link, inv.count, inv.none, inv.same, inv.len,
      r.code, BitVec.add_assoc, visitSites, visitTrace, finishSites, finishTrace, inv.acc, test, grant, marked]
  all_goals exact decrease n

theorem different {b : Word} {s t : State} {q : Request} {m : Memory} {p : Word} {n : Nat} {e : Entry}
    (_entry : CallBoundary b s q) (r : Ready b s q m)
    (inv : BytesAt b s t p (n+1) q m e q.count 92)
    (test : delta q e q.count ≠ 0#64) :
    let route := finishSites false
    Located b t route ∧ observePath t route = finishTrace b p false ∧
    Invariant b s (roll t route) (p+56) n q m 12 := by
  refine ⟨?_,?_,?_⟩
  all_goals try apply Invariant.mk
  all_goals simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, MemWidth.bytes, flags_adv, compare_z, show t.readReg64 .xzr = 0#64 from rfl,
      inv.pc, inv.live, inv.input, inv.output, inv.link, inv.count, inv.none, inv.same, inv.len,
      r.code, BitVec.add_assoc, visitSites, visitTrace, finishSites, finishTrace, inv.acc, test]
  all_goals exact decrease n

end Libp2p.PromiseKeep.ARM64
