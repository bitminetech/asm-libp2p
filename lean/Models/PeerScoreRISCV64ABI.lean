import Models.PeerScoreRISCV64Calls
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Discv5.Baseline
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}


structure Restored (c : Call) (s u : Machine) : Prop where
  status : u.regs.get? .x10 = some 0#64
  stack : u.regs.get? .x2 = some c.stack
  link : u.regs.get? .x1 = some c.caller
  x8 : u.regs.get? .x8 = s.regs.get? .x8
  x9 : u.regs.get? .x9 = s.regs.get? .x9
  x18 : u.regs.get? .x18 = s.regs.get? .x18
  x19 : u.regs.get? .x19 = s.regs.get? .x19
  x20 : u.regs.get? .x20 = s.regs.get? .x20
  x21 : u.regs.get? .x21 = s.regs.get? .x21
  x22 : u.regs.get? .x22 = s.regs.get? .x22
  x23 : u.regs.get? .x23 = s.regs.get? .x23
  x24 : u.regs.get? .x24 = s.regs.get? .x24
  x25 : u.regs.get? .x25 = s.regs.get? .x25
  x26 : u.regs.get? .x26 = s.regs.get? .x26
  x27 : u.regs.get? .x27 = s.regs.get? .x27

def scratch (r : BitVec 5) : Bool := [0,1,10,11,12,17].contains r

def Preserved (f g : File) : Prop := ∀ r, scratch r = false → g r = f r

end Libp2p.PeerScore.RISCV64
