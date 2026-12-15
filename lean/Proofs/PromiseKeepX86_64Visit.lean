import Proofs.PromiseKeepX86_64Bytes
import Requirements.PromiseKeepX86_64Equal

namespace Libp2p.PromiseKeep.X86_64
open X86
open Libp2p.ShellAddress.X86_64 (widened)
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
set_option linter.unusedSimpArgs false

theorem vacant {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {m : Mem} {p : Word} {n : Nat} {e : Entry} {idx : Nat}
    (entry : Boundary rights b s q) (r : Ready b s q m)
    (inv : Invariant b s t p (n+1) q m 15) (bound : n+1 ≤ capacity) (u : Unseen s m idx)
    (atRow : p = record s.regs.rsi idx) (lt : idx < capacity)
    (peer : (s.mem.readSize .q) p = e.peer) (active : e.peer = free) :
    let route := visitSites q.count .vacant
    Located rights b t route ∧ eventPath t route = visitTrace b s.regs.rdi p q.count .vacant ∧
    Invariant b s (roll t route) (p+56) n q m 15 := by
  have nonzero := remaining bound
  have value0 := (u.readRow entry atRow lt).trans peer
  have grant0 := entry.readRow p ⟨idx,lt,atRow⟩
  have advance (d1 d2 : Val) (back : 98#64 + d1 = 15#64) :
      Invariant b s (foldWith d1 d2 t (visitSites q.count .vacant)) (p+56) n q m 15 := by
    constructor <;> simp [foldWith, Located, roll, eventPath, offsets, permits, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, logic, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, Cpu.undefBit, zero, widened,
      show Value.trunc .d 0#64 = 0#64 from by decide, eqFlag, neFlag, entry.branches.loop,
      entry.branches.finishBytes, entry.branches.bytes, entry.branches.advance, entry.branches.finish,
      inv.pc, inv.live, inv.input, inv.output, inv.link, inv.count, inv.none, inv.same, inv.len,
      r.code, BitVec.add_assoc, visitSites, visitTrace, finishSites, finishTrace, nonzero, value0, grant0, active, back]
    all_goals exact decrease n
  have done := advance backDelta byteDelta (by decide +kernel)
  rw [fold_eq] at done
  refine ⟨?_,?_,done⟩
  all_goals simp [Located, roll, eventPath, offsets, permits, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, logic, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, Cpu.undefBit, zero, widened,
      show Value.trunc .d 0#64 = 0#64 from by decide, eqFlag, neFlag, entry.branches.loop,
      entry.branches.finishBytes, entry.branches.bytes, entry.branches.advance, entry.branches.finish,
      inv.pc, inv.live, inv.input, inv.output, inv.link, inv.count, inv.none, inv.same, inv.len,
      r.code, BitVec.add_assoc, visitSites, visitTrace, finishSites, finishTrace, nonzero, value0, grant0, active]

theorem other {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {m : Mem} {p : Word} {n : Nat} {e : Entry} {idx : Nat}
    (entry : Boundary rights b s q) (r : Ready b s q m)
    (inv : Invariant b s t p (n+1) q m 15) (bound : n+1 ≤ capacity) (u : Unseen s m idx)
    (atRow : p = record s.regs.rsi idx) (lt : idx < capacity)
    (peer : (s.mem.readSize .q) p = e.peer) (active : e.peer ≠ free)
    (length : (s.mem.readSize .q) (p+16) = e.length) (len : e.length ≠ size q) :
    let route := visitSites q.count .other
    Located rights b t route ∧ eventPath t route = visitTrace b s.regs.rdi p q.count .other ∧
    Invariant b s (roll t route) (p+56) n q m 15 := by
  have nonzero := remaining bound
  have value0 := (u.readRow entry atRow lt).trans peer
  have grant0 := entry.readRow p ⟨idx,lt,atRow⟩
  have value1 := (u.readLength entry atRow lt).trans length
  have grant1 := entry.readLength p ⟨idx,lt,atRow⟩
  simp at value1 grant1
  have advance (d1 d2 : Val) (back : 98#64 + d1 = 15#64) :
      Invariant b s (foldWith d1 d2 t (visitSites q.count .other)) (p+56) n q m 15 := by
    constructor <;> simp [foldWith, Located, roll, eventPath, offsets, permits, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, logic, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, Cpu.undefBit, zero, widened,
      show Value.trunc .d 0#64 = 0#64 from by decide, eqFlag, neFlag, entry.branches.loop,
      entry.branches.finishBytes, entry.branches.bytes, entry.branches.advance, entry.branches.finish,
      inv.pc, inv.live, inv.input, inv.output, inv.link, inv.count, inv.none, inv.same, inv.len,
      r.code, BitVec.add_assoc, visitSites, visitTrace, finishSites, finishTrace, nonzero, value0, grant0, active, value1, grant1, len, back]
    all_goals exact decrease n
  have done := advance backDelta byteDelta (by decide +kernel)
  rw [fold_eq] at done
  refine ⟨?_,?_,done⟩
  all_goals simp [Located, roll, eventPath, offsets, permits, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, logic, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, Cpu.undefBit, zero, widened,
      show Value.trunc .d 0#64 = 0#64 from by decide, eqFlag, neFlag, entry.branches.loop,
      entry.branches.finishBytes, entry.branches.bytes, entry.branches.advance, entry.branches.finish,
      inv.pc, inv.live, inv.input, inv.output, inv.link, inv.count, inv.none, inv.same, inv.len,
      r.code, BitVec.add_assoc, visitSites, visitTrace, finishSites, finishTrace, nonzero, value0, grant0, active, value1, grant1, len]

theorem beginID {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {m : Mem} {p : Word} {n : Nat} {e : Entry} {idx : Nat}
    (entry : Boundary rights b s q) (r : Ready b s q m)
    (inv : Invariant b s t p (n+1) q m 15) (bound : n+1 ≤ capacity) (u : Unseen s m idx)
    (atRow : p = record s.regs.rsi idx) (lt : idx < capacity)
    (peer : (s.mem.readSize .q) p = e.peer) (active : e.peer ≠ free)
    (length : (s.mem.readSize .q) (p+16) = e.length) (len : e.length = size q) :
    let route := [3, 4, 5, 6, 7] ++ [8, 9, 10] ++ [11, 12]
    Located rights b t route ∧ eventPath t route = [plain b 15 4, plain b 19 2, ⟨(b + 21),3,some (p,8),none⟩, plain b 24 3, plain b 27 2] ++ [⟨(b + 29),4,some ((p + 16),8),none⟩, plain b 33 3, plain b 36 2] ++ [plain b 38 6, plain b 44 6] ∧
    BytesAt b s (roll t route) p (n+1) q m e 0 50 := by
  have nonzero := remaining bound
  have value0 := (u.readRow entry atRow lt).trans peer
  have grant0 := entry.readRow p ⟨idx,lt,atRow⟩
  have value1 := (u.readLength entry atRow lt).trans length
  have grant1 := entry.readLength p ⟨idx,lt,atRow⟩
  simp at value1 grant1
  refine ⟨?_,?_,?_⟩
  all_goals try apply BytesAt.mk
  all_goals simp [Located, roll, eventPath, offsets, permits, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, logic, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, Cpu.undefBit, zero, widened,
      show Value.trunc .d 0#64 = 0#64 from by decide, eqFlag, neFlag, entry.branches.loop,
      entry.branches.finishBytes, entry.branches.bytes, entry.branches.advance, entry.branches.finish,
      inv.pc, inv.live, inv.input, inv.output, inv.link, inv.count, inv.none, inv.same, inv.len,
      r.code, BitVec.add_assoc, visitSites, visitTrace, finishSites, finishTrace, nonzero, value0, grant0, active, value1, grant1, len, show delta q e 0 = 0#64 from rfl]

theorem matched {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {m : Mem} {p : Word} {n : Nat} {e : Entry}
    (entry : Boundary rights b s q) (r : Ready b s q m)
    (inv : BytesAt b s t p (n+1) q m e q.count 79) (inside : InTable s.regs.rsi p)
    (test : delta q e q.count = 0#64) :
    let route := finishSites true
    Located rights b t route ∧ eventPath t route = finishTrace b p true ∧
    Invariant b s (roll t route) (p+56) n q (store m p free) 15 := by
  have marked := (r.mark entry inside).code
  have grant := entry.write p inside
  have advance (d1 d2 : Val) (back : 98#64 + d1 = 15#64) :
      Invariant b s (foldWith d1 d2 t (finishSites true)) (p+56) n q (store m p free) 15 := by
    constructor <;> simp [foldWith, Located, roll, eventPath, offsets, permits, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, logic, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, Cpu.undefBit, zero, widened,
      show Value.trunc .d 0#64 = 0#64 from by decide, eqFlag, neFlag, entry.branches.loop,
      entry.branches.finishBytes, entry.branches.bytes, entry.branches.advance, entry.branches.finish,
      inv.pc, inv.live, inv.input, inv.output, inv.link, inv.count, inv.none, inv.same, inv.len,
      r.code, BitVec.add_assoc, visitSites, visitTrace, finishSites, finishTrace, inv.acc, test, grant, marked, store, back]
    all_goals exact decrease n
  have done := advance backDelta byteDelta (by decide +kernel)
  rw [fold_eq] at done
  refine ⟨?_,?_,done⟩
  all_goals simp [Located, roll, eventPath, offsets, permits, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, logic, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, Cpu.undefBit, zero, widened,
      show Value.trunc .d 0#64 = 0#64 from by decide, eqFlag, neFlag, entry.branches.loop,
      entry.branches.finishBytes, entry.branches.bytes, entry.branches.advance, entry.branches.finish,
      inv.pc, inv.live, inv.input, inv.output, inv.link, inv.count, inv.none, inv.same, inv.len,
      r.code, BitVec.add_assoc, visitSites, visitTrace, finishSites, finishTrace, inv.acc, test, grant, marked, store]

theorem different {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {m : Mem} {p : Word} {n : Nat} {e : Entry}
    (entry : Boundary rights b s q) (r : Ready b s q m)
    (inv : BytesAt b s t p (n+1) q m e q.count 79)
    (test : delta q e q.count ≠ 0#64) :
    let route := finishSites false
    Located rights b t route ∧ eventPath t route = finishTrace b p false ∧
    Invariant b s (roll t route) (p+56) n q m 15 := by
  have advance (d1 d2 : Val) (back : 98#64 + d1 = 15#64) :
      Invariant b s (foldWith d1 d2 t (finishSites false)) (p+56) n q m 15 := by
    constructor <;> simp [foldWith, Located, roll, eventPath, offsets, permits, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, logic, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, Cpu.undefBit, zero, widened,
      show Value.trunc .d 0#64 = 0#64 from by decide, eqFlag, neFlag, entry.branches.loop,
      entry.branches.finishBytes, entry.branches.bytes, entry.branches.advance, entry.branches.finish,
      inv.pc, inv.live, inv.input, inv.output, inv.link, inv.count, inv.none, inv.same, inv.len,
      r.code, BitVec.add_assoc, visitSites, visitTrace, finishSites, finishTrace, inv.acc, test, back]
    all_goals exact decrease n
  have done := advance backDelta byteDelta (by decide +kernel)
  rw [fold_eq] at done
  refine ⟨?_,?_,done⟩
  all_goals simp [Located, roll, eventPath, offsets, permits, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, logic, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, Cpu.undefBit, zero, widened,
      show Value.trunc .d 0#64 = 0#64 from by decide, eqFlag, neFlag, entry.branches.loop,
      entry.branches.finishBytes, entry.branches.bytes, entry.branches.advance, entry.branches.finish,
      inv.pc, inv.live, inv.input, inv.output, inv.link, inv.count, inv.none, inv.same, inv.len,
      r.code, BitVec.add_assoc, visitSites, visitTrace, finishSites, finishTrace, inv.acc, test]

end Libp2p.PromiseKeep.X86_64
