import Requirements.QStreamOfARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.QStreamOf.ARM64
set_option linter.unusedSimpArgs false
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry)
def write (s : State) (r : Reg) (v : Addr) : State :=
  (s.writeReg64 r v).advancePC

def load (s : State) (r : Reg) (address : Addr) : State :=
  write s r (s.mem.read64 address)

def store (s : State) (address value : Addr) : State :=
  (s.setMem (s.mem.write64 address value)).advancePC

def lowWord (x : Addr) : Addr := (x.setWidth 32).setWidth 64

def load32 (s : State) (r : Reg) (address : Addr) : State :=
  write s r ((s.mem.read32 address).setWidth 64)

def mapOperand (s : State) : Addr := s.readReg64 x5 + (s.readReg64 x3 <<< (2 : Nat))

def cmp (s : State) (a b : Addr) : State := (s.setPState (compareFlags a b)).advancePC

def branch (s : State) (taken : Bool) (delta : Addr) : State :=
  if taken then s.setPC (s.pc + delta) else s.advancePC

def effect (i : Fin 23) (s : State) : State :=
  match i.val with
  | 0 => load s x1 (s.readReg64 x1 + 0)
  | 1 => write s x3 (lowWord (s.readReg64 x1))
  | 2 => load s x4 (s.readReg64 .x0 + 1320)
  | 3 => cmp s (s.readReg64 x3) (s.readReg64 x4)
  | 4 => branch s s.pstate.c 60
  | 5 => load s x5 (s.readReg64 .x0 + 1488)
  | 6 => write s x5 (s.readReg64 .x0 + s.readReg64 x5)
  | 7 => load32 s x3 (mapOperand s)
  | 8 => cmp s (s.readReg64 x3) (s.readReg64 x4)
  | 9 => branch s s.pstate.c 40
  | 10 => load s x4 (s.readReg64 .x0 + 1312)
  | 11 => write s x5 368
  | 12 => write s x3 (s.readReg64 x3 * s.readReg64 x5 + s.readReg64 x4)
  | 13 => write s x4 (s.readReg64 .x0 + s.readReg64 x3)
  | 14 => load32 s x5 (s.readReg64 x4 + 4)
  | 15 => branch s (lowWord (s.readReg64 x5) == 0#64) 16
  | 16 => load s x5 (s.readReg64 x4 + 16)
  | 17 => cmp s (s.readReg64 x5) (s.readReg64 x1)
  | 18 => branch s s.pstate.z 8
  | 19 => write s x3 0
  | 20 => store s (s.readReg64 x2 + 0) (s.readReg64 x3)
  | 21 => write s .x0 0
  | _ => s.setPC (s.readReg64 .lr)

private theorem add (a b : Addr) : (AddWithCarry64 a b false).1 = a + b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
  simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]

private theorem fixedLoad (base : Addr) (s : State) (dst reg : Reg) (offset : Addr)
    (notStack : reg ≠ .sp) (grant : s.mem.canRead (s.readReg64 reg + offset) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false dst (.Offset reg offset)) s =
      load s dst (s.readReg64 reg + offset) := by
  simp [program, Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, notStack, grant, Memory.readSized, State.writeReg, load, write]

private theorem mapLoad (base : Addr) (s : State)
    (grant : s.mem.canRead (mapOperand s) 4 = true) :
    (program base).evalInst (.ldr .W32 .W32 false x3 (.RegOffset x5 x3 .UXTX 2)) s =
      load32 s x3 (mapOperand s) := by
  simp [program, Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
    show s.mem.canRead (s.readReg64 x5 + (s.readReg64 x3 <<< (2 : Nat))) 4 = true from grant,
    Memory.readSized, State.writeReg, load32, write, mapOperand]

private theorem liveLoad (base : Addr) (s : State)
    (grant : s.mem.canRead (s.readReg64 x4 + 4#64) 4 = true) :
    (program base).evalInst (.ldr .W32 .W32 false x5 (.Offset x4 4)) s =
      load32 s x5 (s.readReg64 x4 + 4) := by
  simp [program, Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant, Memory.readSized, State.writeReg, load32, write]

private theorem putOutput (base : Addr) (s : State)
    (grant : s.mem.canWrite (s.readReg64 x2) 8 = true) :
    (program base).evalInst (.str .X64 x3 (.Offset x2 0)) s =
      store s (s.readReg64 x2 + 0) (s.readReg64 x3) := by
  simp [program, Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant, Memory.writeSized, store]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3500000 in
theorem instruction_effect (base : Addr) (i : Fin 23) (s : State)
    (grant : accessGranted s instructions[i.val]) :
    (program base).evalInst instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedLoad base s x1 x1 0 (by decide) grant
  · change write s x3 (lowWord (lowWord (0#64 |||
        ((((lowWord (s.readReg64 x1)).setWidth 32) <<< (0 : Nat)).setWidth 64)))) = _
    rw [BitVec.shiftLeft_zero, BitVec.zero_or]
    simp only [lowWord, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]; rfl
  · exact Libp2p.ShellSize.ARM64.load base s x4 1320 grant
  · change cmp s (s.readReg64 x3) (s.readReg64 x4 <<< (0 : Nat)) = _
    rw [BitVec.shiftLeft_zero]; rfl
  · rfl
  · exact Libp2p.ShellSize.ARM64.load base s x5 1488 grant
  · change write s x5 (AddWithCarry64 (s.readReg64 .x0) (s.readReg64 x5 <<< (0 : Nat)) false).1 = _
    rw [BitVec.shiftLeft_zero, add]; rfl
  · exact mapLoad base s grant
  · change cmp s (s.readReg64 x3) (s.readReg64 x4 <<< (0 : Nat)) = _
    rw [BitVec.shiftLeft_zero]; rfl
  · rfl
  · exact Libp2p.ShellSize.ARM64.load base s x4 1312 grant
  · rfl
  · change write s x3 (s.readReg64 x4 + s.readReg64 x3 * s.readReg64 x5) = _
    rw [BitVec.add_comm]; rfl
  · change write s x4 (AddWithCarry64 (s.readReg64 .x0) (s.readReg64 x3 <<< (0 : Nat)) false).1 = _
    rw [BitVec.shiftLeft_zero, add]; rfl
  · exact liveLoad base s grant
  · rfl
  · exact fixedLoad base s x5 x4 16 (by decide) grant
  · change cmp s (s.readReg64 x5) (s.readReg64 x1 <<< (0 : Nat)) = _
    rw [BitVec.shiftLeft_zero]; rfl
  · rfl
  · rfl
  · apply putOutput base s
    change s.mem.canWrite (s.readReg64 x2 + 0#64) 8 = true at grant
    simpa only [BitVec.add_zero] using grant
  · rfl
  · rfl

end Libp2p.QStreamOf.ARM64
