import Proofs.RandomBelowRISCV64Fetch
import Proofs.RandomBelowNumber

noncomputable section
namespace Libp2p.RandomBelow.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
set_option maxRecDepth 30000
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

theorem effect10 (d : Relocation) (s : CPU) :
    retire d 10 s = (s.advance 4).put 29 (s.reg 5 >>> (63 : Nat)) := rfl

theorem effect11 (d : Relocation) (s : CPU) :
    retire d 11 s = (s.advance 2).put 5 (s.reg 5 + s.reg 5) := rfl

theorem effect12 (d : Relocation) (s : CPU) :
    retire d 12 s = (s.advance 2).put 7 (s.reg 7 + s.reg 7) := rfl

theorem effect13 (d : Relocation) (s : CPU) :
    retire d 13 s = (s.advance 2).put 7 (s.reg 7 + s.reg 29) := rfl

theorem effect14 (d : Relocation) (s : CPU) :
    retire d 14 s = (s.advance 4).put 29 (if (s.reg 7).toNat < (s.reg 6).toNat then 1 else 0) := rfl

theorem effect15 (d : Relocation) (s : CPU) :
    retire d 15 s = (s.advance 2).put 29 (s.reg 29 + (-1)) := rfl

theorem effect16 (d : Relocation) (s : CPU) :
    retire d 16 s = (s.advance 4).put 29 (s.reg 29 &&& s.reg 6) := rfl

theorem effect17 (d : Relocation) (s : CPU) :
    retire d 17 s = (s.advance 4).put 7 (s.reg 7 - s.reg 29) := rfl

theorem effect18 (d : Relocation) (s : CPU) :
    retire d 18 s = (s.advance 2).put 28 (s.reg 28 + (-1)) := rfl

def branchTo (s : CPU) (x : Addr) : CPU := {s with pc := x}
@[simp] theorem branchPC (s : CPU) (x : Addr) : (branchTo s x).pc = x := rfl
@[simp] theorem branchReg (s : CPU) (x : Addr) (j : Reg) : (branchTo s x).reg j = s.reg j := rfl
@[simp] theorem branchMem (s : CPU) (x : Addr) : (branchTo s x).mem = s.mem := rfl

theorem effect19 (d : Relocation) (s : CPU) :
    retire d 19 s = if Branch.taken .ne (s.reg 28) (s.reg 0) then branchTo s (s.pc + (-26)) else s.advance 4 := rfl


end Libp2p.RandomBelow.RISCV64
