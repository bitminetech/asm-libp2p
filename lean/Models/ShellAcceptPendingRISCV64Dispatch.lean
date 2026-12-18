import Models.ShellAcceptPendingRISCV64Schedule
import Proofs.Baseline

namespace Libp2p.ShellAcceptPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites)

def Segment (base stop : Address) (safe : Address → Prop) (s : Machine)
    (trace : List Observation) (t : Machine) :=
  ClosedExecution base stop safe s trace t ∧
    ∀ slots : List (List (Address × BitVec 8)), slots.length = trace.length + 1 →
      (∀ w ∈ slots.flatten, safe w.1) →
        Interleaves base stop safe s trace (applyPeerWrites t slots.flatten)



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
  s6 : u.regs.get? .x22 = s.regs.get? .x22
  s5 : u.regs.get? .x21 = s.regs.get? .x21

def Run (p : Placement) (base : Address) (state : Args) (stop : Address) :=
  Segment base stop (PeerSafe p base state stop)



def scanTrace (base : Address) (state : Args) (j : Nat) : Nat → List Observation
  | 0 => fullTrace base
  | n+1 =>
    testTrace base state j ++
    if state.request.slots j = ShellAcceptOne.invalid then []
    else advanceTrace base ++ scanTrace base state (j+1) n

def launchTrace (base : Address) (state : Args) :=
  enterTrace base state ++ (roomTrace base state ++
    if state.request.room < 56 then [] else initTrace base ++ scanTrace base state 0 16)

end Libp2p.ShellAcceptPending.RISCV64
