import Models.ShellCloseRISCV64Schedule
import Proofs.Baseline

namespace Libp2p.ShellClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
structure CloseReady (base : Address) (fd : Word) (u : Machine) : Prop where
  sole : fd ≠ noneSocket
  pc : u.regs.get? .PC = some (base+100)
  descriptor : u.regs.get? .x10 = some fd
  number : u.regs.get? .x17 = some 57#64
  stack : ∃ sp : Address, u.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  fetched : (fetch ()).run u = .ok (.F_Base 0x00000073) u
  decoded : (siteAt 25).encoding.decode.run u = .ok (.ECALL ()) u

/-- Linux consumes the socket and resumes at the instruction after ECALL. -/
def Reply (p : Placement) (base : Address) (u v : Machine) :=
  Stable p u v ∧ v.mem = u.mem ∧ v.regs.get? .x2 = u.regs.get? .x2 ∧
   v.regs.get? .PC = some (base+104)

open Libp2p.VarintLength.RISCV64 (applyPeerWrites)

def Segment (base stop : Address) (safe : Address → Prop) (s : Machine)
    (trace : List Observation) (t : Machine) :=
  ClosedExecution base stop safe s trace t ∧
    ∀ slots : List (List (Address × BitVec 8)), slots.length = trace.length + 1 →
      (∀ w ∈ slots.flatten, safe w.1) →
        Interleaves base stop safe s trace (applyPeerWrites t slots.flatten)


structure Cycle where
  scan : List Observation
  fd : Word

def examine (base d a : Word) (n : Nat) :=
  if d = 0 then (if n = 21 then gapTrace base a else flatTrace base a)
  else recordTrace base a

def itinerary (base d : Word) : List Word → Word → List Cycle
  | [], _ => []
  | fd::rest, a =>
    ⟨examine base d a (rest.length+1),fd⟩ :: itinerary base d rest (advance a d (rest.length+1))

abbrev Continue := Machine → List Observation → Prop

/-- Accumulate a complete instruction trace up to the next ECALL or
    return, with arbitrary permitted peer traffic between retirements. -/
def Walk (p : Placement) (base : Word) (state : Args) (stop : Word) (post : Continue) :
    List Cycle → Machine → List Observation → Prop
  | [], y, tr => post y tr
  | item::rest, y, tr =>
    let seen := tr ++ (item.scan ++ checkTrace base)
    if item.fd = noneSocket then
      Walk p base state stop post rest y (seen ++ tickTrace base)
    else
      ∃ u, Segment base stop (PeerSafe p base state stop) y (seen ++ sendTrace base state) u ∧
        CloseReady base item.fd u ∧ ∀ v, Reply p base u v →
          Walk p base state stop post rest v (reloadTrace base state ++ tickTrace base)

def cost (base : Word) (state : Args) : List Cycle → Nat
  | [] => 0
  | item::rest => item.scan.length + (checkTrace base).length + (tickTrace base).length +
    (if item.fd = noneSocket then 0 else (sendTrace base state).length + 1 + (reloadTrace base state).length) +
    cost base state rest

def calls (items : List Cycle) := released (items.map Cycle.fd)
def fixedPlan (p : Placement) (s : Machine) (base : Word) (q : Args) :=
  itinerary base 0 (fixedSlots p s q) (q.ctx+40)
def dynamicPlan (p : Placement) (s : Machine) (base : Word) (q : Args) :=
  itinerary base q.stride (dynamicSlots p s q) (q.ctx+q.entries)

end Libp2p.ShellClose.RISCV64
