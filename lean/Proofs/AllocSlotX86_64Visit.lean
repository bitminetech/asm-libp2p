import Proofs.AllocSlotX86_64Clear
import Requirements.AllocSlotX86_64Equal

namespace Libp2p.AllocSlot.X86_64
open X86
open Libp2p.ShellAddress.X86_64 (widened)
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
set_option linter.unusedSimpArgs false


theorem skipRow {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {off : Word} {n : Nat} {h : Word}
    (entry : Boundary rights b s q) (inv : Invariant b s t off (n+1) q) (bound : n+1 ≤ capacity)
    (inside : InTable q off) (value : (s.mem.readSize .q) (s.regs.rsi + off) = h)
    (active : h >>> 32 ≠ 0#64) :
    let path := [3, 4, 5, 6, 7, 8, 9, 10] ++ [11, 12, 13]
    Located rights b t path ∧ eventPath t path = [plain b 11 4, plain b 15 2, plain b 17 4, ⟨(b + 21),3,some ((s.regs.rsi + off),8),none⟩, plain b 24 3, plain b 27 4, plain b 31 4, plain b 35 2] ++ [plain b 37 3, plain b 40 4, plain b 44 2] ∧
    Invariant b s (roll t path) (off+BitVec.ofNat 64 (stride q)) n q := by
  have nonzero := remaining bound
  have grant := entry.readRow off inside
  have jump (d1 d2 : Val) (back : 46#64 + d1 = 11#64) :
      Invariant b s (foldWith d1 d2 t ([3, 4, 5, 6, 7, 8, 9, 10] ++ [11, 12, 13])) (off+BitVec.ofNat 64 (stride q)) n q := by
    constructor <;> simp [foldWith, Located, roll, eventPath, offsets, permits, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, logic, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, Cpu.undefBit, zero, widened,
      show Value.trunc .d 0#64 = 0#64 from by decide, eqFlag, entry.branches.loop, entry.branches.found, entry.branches.full, entry.branches.clear, entry.branches.finish, shifted, Regs.get, store, inv.pc,inv.live,inv.link,inv.output,inv.offset,inv.same,BitVec.add_assoc, inv.table,inv.count,inv.size,nonzero,value,grant,active,entry.codeImage,show BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n from decrease n,back]
  have after := jump backDelta clearDelta (by decide +kernel)
  rw [fold_eq] at after
  refine ⟨?_,?_,after⟩
  all_goals simp [Located, roll, eventPath, offsets, permits, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, logic, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, Cpu.undefBit, zero, widened,
      show Value.trunc .d 0#64 = 0#64 from by decide, eqFlag, entry.branches.loop, entry.branches.found, entry.branches.full, entry.branches.clear, entry.branches.finish, shifted, Regs.get, store, inv.pc,inv.live,inv.link,inv.output,inv.offset,inv.same,BitVec.add_assoc, inv.table,inv.count,inv.size,nonzero,value,grant,active,entry.codeImage,show BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n from decrease n]

theorem initRow {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {off : Word} {n : Nat} {h : Word}
    (entry : Boundary rights b s q) (inv : Invariant b s t off (n+1) q) (bound : n+1 ≤ capacity)
    (inside : InTable q off) (value : (s.mem.readSize .q) (s.regs.rsi + off) = h)
    (active : h >>> 32 = 0#64) :
    let path := [3, 4, 5, 6, 7, 8, 9, 10] ++ [14, 15, 16, 17]
    Located rights b t path ∧ eventPath t path = [plain b 11 4, plain b 15 2, plain b 17 4, ⟨(b + 21),3,some ((s.regs.rsi + off),8),none⟩, plain b 24 3, plain b 27 4, plain b 31 4, plain b 35 2] ++ [plain b 46 4, plain b 50 10, plain b 60 3, ⟨(b + 63),3,none,some ((s.regs.rsi + off),8)⟩] ∧
    Cursor b s (roll t path) off (s.regs.rsi + off) q.payload (store s.mem (s.regs.rsi + off) (nextHeader h)) := by
  have nonzero := remaining bound
  have grant := entry.readRow off inside
  have perm := entry.write _ (start inside)
  have size : BitVec.ofNat 64 (stride q) = bytes (q.payload+1) := rfl
  refine ⟨?_,?_,?_⟩
  all_goals try apply Cursor.mk
  all_goals simp [Located, roll, eventPath, offsets, permits, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, logic, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, Cpu.undefBit, zero, widened,
      show Value.trunc .d 0#64 = 0#64 from by decide, eqFlag, entry.branches.loop, entry.branches.found, entry.branches.full, entry.branches.clear, entry.branches.finish, shifted, Regs.get, store, inv.pc,inv.live,inv.link,inv.output,inv.offset,inv.same,BitVec.add_assoc, inv.table,inv.count,inv.size,nonzero,value,grant,active,entry.codeImage,packed active,perm,size]

theorem exhausted {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {off : Word}
    (entry : Boundary rights b s q) (inv : Invariant b s t off 0 q) :
    Located rights b t [3, 4, 24, 25, 26, 27] ∧ eventPath t [3, 4, 24, 25, 26, 27] = [plain b 11 4, plain b 15 2, plain b 89 5, ⟨(b + 94),3,none,some (s.regs.rdx,8)⟩, plain b 97 2, ⟨(b + 99),1,some (s.regs.rsp,8),none⟩] ∧
    Finished b s q (roll t [3, 4, 24, 25, 26, 27]) (store s.mem s.regs.rdx 0) := by
  have w : Writable q s.regs.rsi s.regs.rdx s.regs.rdx := .inl rfl
  have r : Ready b s q s.mem := ⟨entry.codeImage, rfl, fun _ _ => rfl⟩
  have grant := entry.write _ w
  have r' := r.store entry w 0#64
  refine ⟨?_,?_,?_⟩
  all_goals try apply Finished.mk
  all_goals simp [Located, roll, eventPath, offsets, permits, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, logic, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, Cpu.undefBit, zero, widened,
      show Value.trunc .d 0#64 = 0#64 from by decide, eqFlag, entry.branches.loop, entry.branches.found, entry.branches.full, entry.branches.clear, entry.branches.finish, shifted, Regs.get, store, inv.pc,inv.live,inv.link,inv.output,inv.offset,inv.same,BitVec.add_assoc,inv.count,grant,r.code,r',r'.code,entry.readReturn,entry.canonicalRet,r.link,r'.link]

end Libp2p.AllocSlot.X86_64
