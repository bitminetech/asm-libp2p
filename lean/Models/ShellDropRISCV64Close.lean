import Models.ShellDropRISCV64Schedule
import Proofs.Baseline

namespace Libp2p.ShellDrop.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open ShellConnEvent

open Libp2p.VarintLength.RISCV64 (patchWord)

def store (p : Placement) (s : Machine) (address value : Address) :=
  patchWord s (p.physical address) value

def expected (p : Placement) (s : Machine) (state query : Address) (q : Request) :=
  commit (store p) query state q s

structure CloseReady (base : Address) (l : Lease) (u : Machine) : Prop where
  sole : Eligible l
  pc : u.regs.get? .PC = some (base+96)
  descriptor : u.regs.get? .x10 = some l.socket
  number : u.regs.get? .x17 = some 57#64
  stack : ∃ sp : Address, u.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  fetched : (fetch ()).run u = .ok (.F_Base 0x00000073) u
  decoded : (siteAt 24).encoding.decode.run u = .ok (.ECALL ()) u

/-- Linux consumes the socket and resumes at the instruction after ECALL. -/
def Reply (p : Placement) (base : Address) (u v : Machine) :=
  Stable p u v ∧ v.mem = u.mem ∧ v.regs.get? .PC = some (base+100)

end Libp2p.ShellDrop.RISCV64
