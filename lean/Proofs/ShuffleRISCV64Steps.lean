import Proofs.ShuffleRISCV64Invoke
import Proofs.ShuffleRISCV64Fetch
import Proofs.ShuffleAccess

noncomputable section
namespace Libp2p.Shuffle.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

variable {b : Word} {d r f : Relocation} {s t : CPU} {m a : Machine}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 300000

open MplexHeader.RISCV64 (jumpOffset)

def branchTo (s : CPU) (x : Addr) : CPU := {s with pc := x}
theorem effect0 (d : Relocation) (s : CPU) :
    retire d 0 s = (s.advance 2).put 2 (s.reg 2 + (-48)) := rfl

theorem effect1 (d : Relocation) (s : CPU) :
    retire d 1 s = (s.advance 2).write (s.mem.write64 (s.reg 2+40) ((s.reg 1))) := rfl

theorem effect2 (d : Relocation) (s : CPU) :
    retire d 2 s = (s.advance 4).put 5 (s.mem.read64 (s.reg 11+0)) := rfl

theorem effect3 (d : Relocation) (s : CPU) :
    retire d 3 s = (s.advance 4).put 6 (s.mem.read64 (s.reg 11+8)) := rfl

theorem effect4 (d : Relocation) (s : CPU) :
    retire d 4 s = (s.advance 2).put 5 (s.reg 5 <<< (2 : Nat)) := rfl

theorem effect5 (d : Relocation) (s : CPU) :
    retire d 5 s = (s.advance 2).put 5 (s.reg 5 + s.reg 10) := rfl

theorem effect6 (d : Relocation) (s : CPU) :
    retire d 6 s = (s.advance 2).write (s.mem.write64 (s.reg 2+8) ((s.reg 12))) := rfl

theorem effect7 (d : Relocation) (s : CPU) :
    retire d 7 s = (s.advance 2).write (s.mem.write64 (s.reg 2+16) ((s.reg 5))) := rfl

theorem effect8 (d : Relocation) (s : CPU) :
    retire d 8 s = (s.advance 2).put 7 (s.reg 0 + 1) := rfl

theorem effect9 (d : Relocation) (s : CPU) :
    retire d 9 s = if Branch.taken .geu (s.reg 7) (s.reg 6) then branchTo s (s.pc+52) else s.advance 4 := rfl

theorem effect10 (d : Relocation) (s : CPU) :
    retire d 10 s = (s.advance 2).write (s.mem.write64 (s.reg 2+0) ((s.reg 6))) := rfl

theorem effect11 (d : Relocation) (s : CPU) :
    retire d 11 s = (s.advance 2).put 6 (s.reg 6 + (-1)) := rfl

theorem effect12 (d : Relocation) (s : CPU) :
    retire d 12 s = (s.advance 2).write (s.mem.write64 (s.reg 2+24) ((s.reg 6))) := rfl

theorem effect13 (d : Relocation) (s : CPU) :
    retire d 13 s = (s.advance 2).put 10 (s.mem.read64 (s.reg 2+8)) := rfl

theorem effect14 (d : Relocation) (s : CPU) :
    retire d 14 s = (s.advance 2).put 11 (s.reg 0 + s.reg 2) := rfl

theorem effect15 (d : Relocation) (s : CPU) :
    retire d 15 s = branchTo (s.put 1 (s.pc+4)) (s.pc+(jumpOffset d).signExtend 64) := rfl

theorem effect16 (d : Relocation) (s : CPU) :
    retire d 16 s = (s.advance 2).put 5 (s.mem.read64 (s.reg 2+0)) := rfl

theorem effect17 (d : Relocation) (s : CPU) :
    retire d 17 s = (s.advance 2).put 7 (s.mem.read64 (s.reg 2+16)) := rfl

theorem effect18 (d : Relocation) (s : CPU) :
    retire d 18 s = (s.advance 2).put 6 (s.mem.read64 (s.reg 2+24)) := rfl

theorem effect19 (d : Relocation) (s : CPU) :
    retire d 19 s = (s.advance 2).put 5 (s.reg 5 <<< (2 : Nat)) := rfl

theorem effect20 (d : Relocation) (s : CPU) :
    retire d 20 s = (s.advance 2).put 5 (s.reg 5 + s.reg 7) := rfl

theorem effect21 (d : Relocation) (s : CPU) :
    retire d 21 s = (s.advance 4).put 28 (s.reg 6 <<< (2 : Nat)) := rfl

theorem effect22 (d : Relocation) (s : CPU) :
    retire d 22 s = (s.advance 2).put 28 (s.reg 28 + s.reg 7) := rfl

theorem effect23 (d : Relocation) (s : CPU) :
    retire d 23 s = (s.advance 4).put 29 ((s.mem.read32 (s.reg 5+0)).signExtend 64) := rfl

theorem effect24 (d : Relocation) (s : CPU) :
    retire d 24 s = (s.advance 4).put 30 ((s.mem.read32 (s.reg 28+0)).signExtend 64) := rfl

theorem effect25 (d : Relocation) (s : CPU) :
    retire d 25 s = (s.advance 4).write (s.mem.write32 (s.reg 5+0) ((s.reg 30).setWidth 32)) := rfl

theorem effect26 (d : Relocation) (s : CPU) :
    retire d 26 s = (s.advance 4).write (s.mem.write32 (s.reg 28+0) ((s.reg 29).setWidth 32)) := rfl

theorem effect27 (d : Relocation) (s : CPU) :
    retire d 27 s = branchTo s (s.pc+(-52)) := rfl

theorem effect28 (d : Relocation) (s : CPU) :
    retire d 28 s = (s.advance 2).put 10 (s.reg 0 + 0) := rfl

theorem effect29 (d : Relocation) (s : CPU) :
    retire d 29 s = (s.advance 2).put 1 (s.mem.read64 (s.reg 2+40)) := rfl

theorem effect30 (d : Relocation) (s : CPU) :
    retire d 30 s = (s.advance 2).put 2 (s.reg 2 + 48) := rfl

theorem effect31 (d : Relocation) (s : CPU) :
    retire d 31 s = branchTo s (s.reg 1 &&& ~~~(1 : Addr)) := rfl


end Libp2p.Shuffle.RISCV64
