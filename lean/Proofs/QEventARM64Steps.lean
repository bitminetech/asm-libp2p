import Requirements.QEventARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.QEvent.ARM64
set_option linter.unusedSimpArgs false
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry)
def write (s : State) (r : Reg) (v : Addr) : State :=
  (s.writeReg64 r v).advancePC

def load (s : State) (r : Reg) (address : Addr) : State :=
  write s r (s.mem.read64 address)

def store (s : State) (address value : Addr) : State :=
  (s.setMem (s.mem.write64 address value)).advancePC

def cmp (s : State) (a b : Addr) : State := (s.setPState (compareFlags a b)).advancePC

def branch (s : State) (taken : Bool) (delta : Addr) : State :=
  if taken then s.setPC (s.pc + delta) else s.advancePC

def effect (i : Fin 21) (s : State) : State :=
  match i.val with
  | 0 => load s x9 (s.readReg64 x1 + 0)
  | 1 => load s x10 (s.readReg64 x1 + 8)
  | 2 => load s x11 (s.readReg64 .x0 + 0)
  | 3 => load s x12 (s.readReg64 .x0 + 16)
  | 4 => write s x11 (s.readReg64 x11 - 24)
  | 5 => write s x11 (s.readReg64 x11 - s.readReg64 x12)
  | 6 => cmp s (s.readReg64 x11) (s.readReg64 x10)
  | 7 => branch s (!s.pstate.c) 48
  | 8 => write s x13 (s.readReg64 x12 + 24)
  | 9 => write s x14 (s.readReg64 .x0 + s.readReg64 x13)
  | 10 => write s x12 (s.readReg64 x12 + s.readReg64 x10)
  | 11 => store s (s.readReg64 .x0 + 16) (s.readReg64 x12)
  | 12 => write s x15 (s.readReg64 x14 + s.readReg64 x10)
  | 13 => store s (s.readReg64 x15 + (0#64 - 8)) 0
  | 14 => store s (s.readReg64 x14 + 0) (s.readReg64 x10)
  | 15 => store s (s.readReg64 x14 + 8) (s.readReg64 x9)
  | 16 => store s (s.readReg64 x2 + 0) (s.readReg64 x13)
  | 17 => write s .x0 0
  | 19 => write s .x0 1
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

private theorem put (base : Addr) (s : State) (src reg : Reg) (offset : Addr)
    (notStack : reg ≠ .sp) (grant : s.mem.canWrite (s.readReg64 reg + offset) 8 = true) :
    (program base).evalInst (.str .X64 src (.Offset reg offset)) s =
      store s (s.readReg64 reg + offset) (s.readReg64 src) := by
  simp [program, Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, notStack, grant, Memory.writeSized, store]

private theorem sub_value (x y : Addr) : (evalAddSub .W64 .SUB x y none).1 = x - y := by
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).setWidth 64 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65)]
  rw [BitVec.setWidth_not (by decide), BitVec.setWidth_eq, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  ac_rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4500000 in
theorem instruction_effect (base : Addr) (i : Fin 21) (s : State)
    (grant : accessGranted s instructions[i.val]) :
    (program base).evalInst instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedLoad base s x9 x1 0 (by decide) grant
  · exact fixedLoad base s x10 x1 8 (by decide) grant
  · exact fixedLoad base s x11 .x0 0 (by decide) grant
  · exact fixedLoad base s x12 .x0 16 (by decide) grant
  · change write s x11 (evalAddSub .W64 .SUB (s.readReg64 x11) 24 none).1 = _
    rw [sub_value]; rfl
  · change write s x11 (evalAddSub .W64 .SUB (s.readReg64 x11) (s.readReg64 x12 <<< 0) none).1 = _
    rw [BitVec.shiftLeft_zero, sub_value]; rfl
  · exact Libp2p.ShellSize.ARM64.cmp base s x11 x10
  · rfl
  · exact Libp2p.ShellSize.ARM64.add_imm base s x13 x12 24
  · change write s x14 (AddWithCarry64 (s.readReg64 .x0) (s.readReg64 x13 <<< 0) false).1 = _
    rw [BitVec.shiftLeft_zero, add]; rfl
  · change write s x12 (AddWithCarry64 (s.readReg64 x12) (s.readReg64 x10 <<< 0) false).1 = _
    rw [BitVec.shiftLeft_zero, add]; rfl
  · exact put base s x12 .x0 16 (by decide) grant
  · change write s x15 (AddWithCarry64 (s.readReg64 x14) (s.readReg64 x10 <<< 0) false).1 = _
    rw [BitVec.shiftLeft_zero, add]; rfl
  · change (if !s.mem.canWrite (s.readReg64 x15 + (0#64 - 8)) 8 then _ else _) = _
    change s.mem.canWrite (s.readReg64 x15 + (0#64 - 8)) 8 = true at grant
    rw [grant]; rfl
  · exact put base s x10 x14 0 (by decide) grant
  · exact put base s x9 x14 8 (by decide) grant
  · exact put base s x13 x2 0 (by decide) grant
  · rfl
  · rfl
  · rfl
  · rfl

end Libp2p.QEvent.ARM64
