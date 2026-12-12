import Models.McSentARM64
import Proofs.SeenDeliveredARM64Steps
import Proofs.ShellAddressARM64Steps

namespace Libp2p.McSent.ARM64
open Arm64
open Libp2p.SeenDelivered.ARM64 (load write permitted)
open Libp2p.VarintLength.ARM64 (compareFlags)

abbrev r : BitVec 5 → Reg := .gpr

def counterAddressOf (s : State) : Word := (evalAddrMode s (.RegOffset .x4 .x2 .UXTX 3)).1

def stepEffect (s : State) : Nat → State
  | 0 => write s (r 9) (s.readReg64 .x2)
  | 1 =>
    let query := s.readReg64 .x1
    ((s.writeReg64 .x1 (s.mem.read64 query)).writeReg64 (r 7) (s.mem.read64 (query + 8))).advancePC
  | 2 => write s .x2 (evalBitfield .W64 .UBFM 0 (s.readReg64 .x1) 5 63)
  | 3 => write s .x3 (s.readReg64 .x1 &&& 31)
  | 4 => write s .x3 (evalBitfield .W64 .UBFM (s.readReg64 .x3) (s.readReg64 .x3) 63 62)
  | 5 => write s .x4 (s.readReg64 .x0 + 80)
  | 6 => load s .x5 (counterAddressOf s)
  | 7 => write s .x6 (shift64 (s.readReg64 .x5) .LSR (s.readReg64 .x3).toNat)
  | 8 => write s .x6 (s.readReg64 .x6 &&& 3)
  | 9 => (s.setPState (compareFlags (s.readReg64 (r 7)) 3)).advancePC
  | 10 => write s (r 8) 3
  | 11 => write s (r 7) (if !s.pstate.c then s.readReg64 (r 7) else s.readReg64 (r 8))
  | 12 => write s .x0 0
  | 13 => (s.setPState (compareFlags (s.readReg64 .x6) (s.readReg64 (r 7)))).advancePC
  | 14 => if s.pstate.c then s.setPC (s.pc + 24) else s.advancePC
  | 15 => write s (r 8) 1
  | 16 => write s (r 8) (shift64 (s.readReg64 (r 8)) .LSL (s.readReg64 .x3).toNat)
  | 17 => write s .x5 (s.readReg64 .x5 + s.readReg64 (r 8))
  | 18 => (s.setMem (s.mem.write64 (counterAddressOf s) (s.readReg64 .x5))).advancePC
  | 19 => write s .x0 1
  | 20 => (s.setMem (s.mem.write64 (s.readReg64 (r 9)) (s.readReg64 .x0))).advancePC
  | 21 => write s .x0 0
  | _ => s.setPC (s.readReg64 .lr)

private theorem addShiftZero (base : Word) (s : State) (dst src1 src2 : Reg) :
    (program base).evalInst (.addSubShift .W64 .ADD dst src1 src2 .LSL 0) s =
      write s dst (s.readReg64 src1 + s.readReg64 src2) := by
  change (s.writeReg64 dst (evalAddSub .W64 .ADD (s.readReg64 src1)
    (s.readReg64 src2 <<< 0) none).1).advancePC = _
  rw [BitVec.shiftLeft_zero]
  change (s.writeReg64 dst ((0#65 + ((s.readReg64 src2).setWidth 65 +
    (s.readReg64 src1).setWidth 65)).setWidth 64)).advancePC = _
  rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
  simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm, write]

set_option maxRecDepth 5000 in
set_option linter.unusedSimpArgs false in
theorem instruction_effect (base : Word) (i : Fin 23) (s : State)
    (grant : permitted s instructions[i.val]) :
    (program base).evalInst instructions[i.val] s = stepEffect s i.val := by
  obtain ⟨i, bound⟩ := i
  have site : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨
      i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 := by omega
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change write s (r 9) (0#64 ||| (s.readReg64 .x2 <<< 0)) = _
    simp [stepEffect, BitVec.shiftLeft_zero]
  · change s.mem.canRead (s.readReg64 .x1 + 0#64) 8 = true ∧
        s.mem.canRead ((s.readReg64 .x1 + 0#64) + 8#64) 8 = true at grant
    rw [BitVec.add_zero] at grant
    rcases grant with ⟨first, second⟩
    change (program base).evalInst (.ldp .W64 false .x1 (r 7) (.Offset .x1 0)) s = _
    simp [Program.evalInst, execInstWithSvc, execLdp, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, first, second, Memory.readSized,
      State.writeReg, stepEffect]
  · rfl
  · rfl
  · rfl
  · change (s.writeReg64 .x4 (AddWithCarry64 (s.readReg64 .x0) 80 false).1).advancePC = _
    simp [stepEffect, write, AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]
  · change s.mem.canRead (counterAddressOf s) 8 = true at grant
    change (program base).evalInst (.ldr .W64 .X64 false .x5 (.RegOffset .x4 .x2 .UXTX 3)) s = _
    unfold counterAddressOf at grant
    have noWriteback : (evalAddrMode s (.RegOffset .x4 .x2 .UXTX 3)).2 = none := rfl
    simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, Memory.readSized, State.writeReg, counterAddressOf, grant, noWriteback, stepEffect, load, write]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact ShellSize.ARM64.cmp base s .x6 (r 7)
  · rfl
  · rfl
  · rfl
  · exact addShiftZero base s .x5 .x5 (r 8)
  · change s.mem.canWrite (counterAddressOf s) 8 = true at grant
    change (program base).evalInst (.str .X64 .x5 (.RegOffset .x4 .x2 .UXTX 3)) s = _
    unfold counterAddressOf at grant
    have noWriteback : (evalAddrMode s (.RegOffset .x4 .x2 .UXTX 3)).2 = none := rfl
    simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, Memory.writeSized, counterAddressOf, grant, noWriteback, stepEffect]
  · rfl
  · apply ShellSize.ARM64.store base s .x0 (r 9) (by decide)
    change s.mem.canWrite (s.readReg64 (r 9) + 0#64) 8 = true at grant
    simpa using grant
  · rfl
  · rfl

end Libp2p.McSent.ARM64
