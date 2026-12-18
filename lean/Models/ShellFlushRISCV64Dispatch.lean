import Models.ShellFlushRISCV64Trace
import Proofs.Baseline

namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

structure Preserved (p : Placement) (s : Machine) (state : Args) (stop : Address) (u : Machine) :
    Prop where
  stable : Stable p s u
  pc : u.regs.get? .PC = some stop
  link : u.regs.get? .x1 = s.regs.get? .x1
  sp : u.regs.get? .x2 = some state.sp
  s1 : u.regs.get? .x9 = s.regs.get? .x9
  s2 : u.regs.get? .x18 = s.regs.get? .x18
  s3 : u.regs.get? .x19 = s.regs.get? .x19
  s4 : u.regs.get? .x20 = s.regs.get? .x20
  s5 : u.regs.get? .x21 = s.regs.get? .x21

def Run (p : Placement) (base : Address) (state : Args) (stop : Address) :=
  Segment base stop (PeerSafe p base state stop)

def launch (p : Placement) (s : Machine) (base : Address) (state : Args) (stop : Address)
    (send : Service) (finish : Machine → Prop) (post : Continue) :=
  let enter := enterTrace base state
  let reserve := enter ++ reserveTrace base state
  let completed := fun y tr => ∃ t, Run p base state stop y (tr ++ leaveTrace base state) t ∧ finish t
  if state.used = 0 then completed s (enter ++ okTrace base)
  else if state.request.room < 64 then completed s reserve
  else Sends p s base state stop post (plan state.request state.used send) s
         (reserve ++ readyTrace base)

end Libp2p.ShellFlush.RISCV64
