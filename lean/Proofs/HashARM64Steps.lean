import Requirements.HashARM64
import Proofs.ShellSizeARM64Steps
import Proofs.CopyARM64Steps

namespace Libp2p.Hash.ARM64

open Arm64
set_option maxRecDepth 5000

def write (s : State) (r : Reg) (v : Addr) : State :=
  (s.writeReg64 r v).advancePC

def loadByte (s : State) : State :=
  write (s.writeReg64 .x0 (s.readReg64 .x0 + 1)) x5
    ((s.mem.read8 (s.readReg64 .x0)).setWidth 64)

def branch (s : State) : State :=
  if s.readReg64 x1 == 0 then s.setPC (s.pc + 24) else s.advancePC

def effect (site : Fin 16) (s : State) : State :=
  match site.val with
  | 0 => write s x1 (s.mem.read64 (s.readReg64 x1))
  | 1 => write s x3 0x2325
  | 2 => write s x3 ((s.readReg64 x3 &&& 0xffffffff0000ffff) ||| 0x84220000)
  | 3 => write s x3 ((s.readReg64 x3 &&& 0xffff0000ffffffff) ||| 0x9ce400000000)
  | 4 => write s x3 ((s.readReg64 x3 &&& 0x0000ffffffffffff) ||| 0xcbf2000000000000)
  | 5 => write s x4 0x1b3
  | 6 => write s x4 ((s.readReg64 x4 &&& 0xffff0000ffffffff) ||| 0x10000000000)
  | 7 => branch s
  | 8 => loadByte s
  | 9 => write s x3 (s.readReg64 x3 ^^^ s.readReg64 x5)
  | 10 => write s x3 (s.readReg64 x3 * s.readReg64 x4)
  | 11 => write s x1 (s.readReg64 x1 - 1)
  | 12 => s.setPC (s.pc - 20)
  | 13 => (s.setMem (s.mem.write64 (s.readReg64 x2) (s.readReg64 x3))).advancePC
  | 14 => write s .x0 0
  | _ => s.setPC (s.readReg64 .lr)

theorem instruction_effect (base : Addr) (i : Fin 16) (s : State)
    (grant : accessGranted s instructions[i.val]) :
    (program base).evalInst instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have site : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change s.mem.canRead (s.readReg64 x1 + 0#64) 8 = true at grant
    rw [BitVec.add_zero] at grant
    change (program base).evalInst (.ldr .W64 .X64 false x1 (.Offset x1 0)) s = _
    simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant, Memory.readSized,
      State.writeReg, effect, write]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change s.mem.canRead (s.readReg64 .x0) 1 = true at grant
    change (program base).evalInst (.ldr .W32 .B8 false x5 (.PostIndex .x0 1)) s = _
    simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant, Memory.readSized,
      State.writeReg, effect, loadByte, write, BitVec.setWidth_setWidth_of_le]
  · change write s x3 (s.readReg64 x3 ^^^ (s.readReg64 x5 <<< (0 : Nat))) = _
    rw [BitVec.shiftLeft_zero]
    rfl
  · change write s x3 (0#64 + s.readReg64 x3 * s.readReg64 x4) = _
    rw [BitVec.zero_add]
    rfl
  · change write s x1 (AddWithCarry64 (s.readReg64 x1) (~~~1#64) true).1 = _
    rw [Libp2p.Copy.ARM64.subtract]
    rfl
  · change s.setPC (s.pc + (-20 : Addr)) = s.setPC (s.pc - 20)
    rw [BitVec.sub_eq_add_neg]
  · have writable : s.mem.canWrite (s.readReg64 x2) 8 = true := by
      change s.mem.canWrite (s.readReg64 x2 + 0#64) 8 = true at grant
      simpa only [BitVec.add_zero] using grant
    change (program base).evalInst (.str .X64 x3 (.Offset x2 0)) s = _
    simpa [effect] using Libp2p.ShellSize.ARM64.store base s x3 x2 (by decide) writable
  · rfl
  · rfl

end Libp2p.Hash.ARM64
