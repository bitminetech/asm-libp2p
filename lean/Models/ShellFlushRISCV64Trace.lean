import Models.ShellFlushRISCV64Schedule
import Proofs.Baseline

namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites)

def Segment (base stop : Address) (safe : Address → Prop) (s : Machine)
    (trace : List Observation) (t : Machine) :=
  ClosedExecution base stop safe s trace t ∧
    ∀ slots : List (List (Address × BitVec 8)), slots.length = trace.length + 1 →
      (∀ w ∈ slots.flatten, safe w.1) →
        Interleaves base stop safe s trace (applyPeerWrites t slots.flatten)



def response : Reply → Word
  | .accepted n => word n
  | .blocked => -11
  | .failed e => -(word e)

structure SendReady (p : Placement) (s : Machine) (base : Address) (state : Args)
    (a : Attempt) (u : Machine) : Prop where
  exclusive : ShellDrop.Eligible state.lease
  size : 0 < a.length ∧ a.offset + a.length = state.used
  pc : u.regs.get? .PC = some (base+120)
  descriptor : u.regs.get? .x10 = some state.lease.socket
  pointer : u.regs.get? .x11 = some (state.ctx+32+word a.offset)
  count : u.regs.get? .x12 = some (word a.length)
  flags : u.regs.get? .x13 = some 0x4040#64
  address : u.regs.get? .x14 = some 0#64
  sizeZero : u.regs.get? .x15 = some 0#64
  number : u.regs.get? .x17 = some 206#64
  stack : u.regs.get? .x2 = some state.frame ∧ state.frame.toNat % 16 = 0
  payload : ∀ i < a.length, let addr := state.ctx+32+word a.offset+word i
                           p.readable addr ∧ p.ordinary (p.physical addr) ∧
                             (p.view u).byteAt addr = (p.view s).byteAt addr
  fetched : (fetch ()).run u = .ok (.F_Base 0x00000073) u
  decoded : (siteAt 30).encoding.decode.run u = .ok (.ECALL ()) u

/-- The synchronous Linux sendto borrows the suffix, leaves memory untouched,
    and returns the byte count or negated errno in a0. -/
structure Resume (p : Placement) (base : Address) (rc : Reply) (u v : Machine) : Prop where
  stable : Stable p u v
  memory : v.mem = u.mem
  keep : ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → v.regs.get? r = u.regs.get? r
  result : v.regs.get? .x10 = some (response rc)
  pc : v.regs.get? .PC = some (base+124)

def answered (base : Word) (a : Attempt) :=
  replyTrace base ++ match a.reply with
    | .blocked => []
    | .accepted 0 => zeroTrace base
    | .failed _ => zeroTrace base ++ testTrace base ++ failedTrace base
    | .accepted (_+1) => zeroTrace base ++ testTrace base ++ creditTrace base

abbrev Continue := Machine → List Observation → Prop

def Sends (p : Placement) (s : Machine) (base : Address) (state : Args) (stop : Address)
    (post : Continue) : List Attempt → Machine → List Observation → Prop
  | [], y, tr => post y tr
  | a::rest, y, tr =>
    ∃ u, Segment base stop (PeerSafe p base state stop) y (tr ++ sendTrace base state) u ∧
      SendReady p s base state a u ∧
      ∀ v, Resume p base a.reply u v → Sends p s base state stop post rest v (answered base a)

end Libp2p.ShellFlush.RISCV64
