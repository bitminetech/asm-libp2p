import Proofs.AllocSlotARM64Clear
import Requirements.AllocSlotARM64Equal

namespace Libp2p.AllocSlot.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags)
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
set_option linter.unusedSimpArgs false


theorem skipRow {b : Word} {s t : State} {q : Request} {off : Word} {n : Nat} {h : Word}
    (entry : CallBoundary b s q) (inv : Invariant b s t off (n+1) q) (bound : n+1 ≤ capacity)
    (inside : InTable q off) (value : s.mem.read64 ((s.readReg64 .x1) + off) = h)
    (active : h >>> 32 ≠ 0#64) :
    let path := [3, 4, 5, 6, 7, 8, 9] ++ [10, 11, 12]
    Located b t path ∧ observePath t path = [((b + 12), []), ((b + 16), []), ((b + 20), []), ((b + 24), [.read ((s.readReg64 .x1) + off) 8]), ((b + 28), []), ((b + 32), []), ((b + 36), [])] ++ [((b + 40), []), ((b + 44), []), ((b + 48), [])] ∧
    Invariant b s (roll t path) (off+BitVec.ofNat 64 (stride q)) n q := by
  have nonzero := remaining bound
  have grant := entry.readRow off inside
  refine ⟨?_,?_,?_⟩
  all_goals try apply Invariant.mk
  all_goals simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, MemWidth.bytes, flags_adv, compare_z, show t.readReg64 .xzr = 0#64 from rfl, inv.pc,inv.live,inv.link,inv.output,inv.offset,inv.same,BitVec.add_assoc, inv.table,inv.count,inv.size,nonzero,value,grant,active,entry.code,show BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n from decrease n]

theorem initRow {b : Word} {s t : State} {q : Request} {off : Word} {n : Nat} {h : Word}
    (entry : CallBoundary b s q) (inv : Invariant b s t off (n+1) q) (bound : n+1 ≤ capacity)
    (inside : InTable q off) (value : s.mem.read64 ((s.readReg64 .x1) + off) = h)
    (active : h >>> 32 = 0#64) :
    let path := [3, 4, 5, 6, 7, 8, 9] ++ [13, 14, 15, 16]
    Located b t path ∧ observePath t path = [((b + 12), []), ((b + 16), []), ((b + 20), []), ((b + 24), [.read ((s.readReg64 .x1) + off) 8]), ((b + 28), []), ((b + 32), []), ((b + 36), [])] ++ [((b + 52), []), ((b + 56), []), ((b + 60), []), ((b + 64), [.write ((s.readReg64 .x1) + off) 8])] ∧
    Cursor b s (roll t path) off ((s.readReg64 .x1) + off) q.payload (Memory.write64 s.mem ((s.readReg64 .x1) + off) (nextHeader h)) := by
  have nonzero := remaining bound
  have grant := entry.readRow off inside
  have perm := entry.write _ (start inside)
  have size : BitVec.ofNat 64 (stride q) = bytes (q.payload+1) := rfl
  refine ⟨?_,?_,?_⟩
  all_goals try apply Cursor.mk
  all_goals simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, MemWidth.bytes, flags_adv, compare_z, show t.readReg64 .xzr = 0#64 from rfl, inv.pc,inv.live,inv.link,inv.output,inv.offset,inv.same,BitVec.add_assoc, inv.table,inv.count,inv.size,nonzero,value,grant,active,entry.code,packed active,perm,size]

theorem exhausted {b : Word} {s t : State} {q : Request} {off : Word}
    (entry : CallBoundary b s q) (inv : Invariant b s t off 0 q) :
    Located b t [3, 4, 23, 24, 25, 26] ∧ observePath t [3, 4, 23, 24, 25, 26] = [((b + 12), []), ((b + 16), []), ((b + 92), []), ((b + 96), [.write (s.readReg64 .x2) 8]), ((b + 100), []), ((b + 104), [])] ∧
    Finished b s q (roll t [3, 4, 23, 24, 25, 26]) (Memory.write64 s.mem (s.readReg64 .x2) 0) := by
  have w : Writable q (s.readReg64 .x1) (s.readReg64 .x2) (s.readReg64 .x2) := .inl rfl
  have r : Ready b s q s.mem := ⟨entry.code, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  have grant := entry.write _ w
  have r' := r.store entry w 0#64
  refine ⟨?_,?_,?_⟩
  all_goals try apply Finished.mk
  all_goals simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, MemWidth.bytes, flags_adv, compare_z, show t.readReg64 .xzr = 0#64 from rfl, inv.pc,inv.live,inv.link,inv.output,inv.offset,inv.same,BitVec.add_assoc,inv.count,grant,r.code,r',r'.code,r.code,grant]

end Libp2p.AllocSlot.ARM64
