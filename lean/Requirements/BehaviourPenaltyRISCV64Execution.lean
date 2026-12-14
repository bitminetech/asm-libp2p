import Requirements.BehaviourPenaltyRISCV64
import Proofs.VarintLengthRISCV64Concurrency
import Models.RISCV64FFlags

namespace Libp2p.BehaviourPenalty.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchByte patchWord applyPeerWrites)

structure Single (c : Call) (site : Site) (s t : Machine) : Prop where
  pc : s.regs.get? .PC = some (addressAt c.base site.offset)
  inside : s.regs.get? .PC ≠ some c.back
  fetched : (fetch ()).run s = .ok (Encoding.fetchResult site.encoding) s
  decoded : site.encoding.decode.run s = .ok site.instr s
  retired : (retireDecoded site.encoding.width site.instr).run s = .ok true t

structure PeerSafe (c : Call) (p : Placement) (peer : Address) : Prop where
  ordinary : p.ordinary peer
  code : ∀ i < executableExtent, p.physical (addressAt c.base i) ≠ peer
  buffers : ∀ arg ∈ c.buffers, ∀ i < 8, p.physical (addressAt arg i) ≠ peer
  returnCode : ∀ i < 2, p.physical (addressAt c.back i) ≠ peer

structure TraceEvent where
  pc : Address
  granules : List (Address × Nat)
  data : Option (Bool × Address × Nat)

def observed (c : Call) (site : Site) (s : Machine) : TraceEvent :=
  let address := addressAt c.base site.offset
  let encoding : VarintLength.RISCV64.Encoding := match site.encoding with
    | .compressed word => .compressed word
    | .base word => .base word
  ⟨address, VarintLength.RISCV64.granulesAt address encoding,
    match site.scalar with
    | .LOAD (_, src, _, _, bytes) => (projectReg s src).map fun a => (false, a, bytes.toNat)
    | .STORE (_, _, dst, bytes) => (projectReg s dst).map fun a => (true, a, bytes.toNat)
    | _ => none⟩

def expectedAt (c : Call) (site : Site) : TraceEvent :=
  let address := addressAt c.base site.offset
  let encoding : VarintLength.RISCV64.Encoding := match site.encoding with
    | .compressed word => .compressed word
    | .base word => .base word
  ⟨address, VarintLength.RISCV64.granulesAt address encoding,
    if site.offset = 0 then some (false, c.count, 8)
    else if site.offset = 2 then some (false, c.counter, 8)
    else if site.offset = 336 then some (true, c.counter, 8)
    else none⟩

noncomputable def expectedTrace (c : Call) (path : List Nat) : List TraceEvent :=
  path.filterMap fun offset => (siteAt offset).map (expectedAt c)

structure ObservedStep (c : Call) (event : TraceEvent) (s t : Machine) : Prop where
  linked : ∃ site ∈ scalarSites, Single c site s t ∧ event = observed c site s

inductive Closed (c : Call) (p : Placement) : Machine → List TraceEvent → Machine → Prop
  | done (s : Machine) (returned : s.regs.get? .PC = some c.back) : Closed c p s [] s
  | next {s t final : Machine} {event : TraceEvent} {events : List TraceEvent}
      (step : ∀ writes, (∀ w ∈ writes, PeerSafe c p w.1) →
        ObservedStep c event (applyPeerWrites s writes) (applyPeerWrites t writes))
      (rest : Closed c p t events final) : Closed c p s (event :: events) final

inductive Interleaves (c : Call) (p : Placement) : Machine → List TraceEvent → Machine → Prop
  | done (s : Machine) (returned : s.regs.get? .PC = some c.back) : Interleaves c p s [] s
  | cpu {s t final : Machine} {event : TraceEvent} {events : List TraceEvent}
      (step : ObservedStep c event s t) (rest : Interleaves c p t events final) :
      Interleaves c p s (event :: events) final
  | peer {s final : Machine} {events : List TraceEvent} (address : Address) (byte : BitVec 8)
      (allowed : PeerSafe c p address) (rest : Interleaves c p (patchByte s address byte) events final) :
      Interleaves c p s events final

def KeepsControl (s t : Machine) : Prop :=
  t.regs.get? .fcsr = s.regs.get? .fcsr ∧ t.regs.get? .mstatus = s.regs.get? .mstatus

def byteTraffic (events : List TraceEvent) : List (Bool × Address × Nat) :=
  events.filterMap TraceEvent.data

def bufferTraffic (c : Call) : List (Bool × Address × Nat) :=
  [(false, c.count, 8), (false, c.counter, 8), (true, c.counter, 8)]

def raisedFlags (flags : Exceptions) : BitVec 5 :=
  (if flags.invalid then 16#5 else 0) ||| (if flags.inexact then 1#5 else 0)

structure TailResult (c : Call) (p : Placement) (before final : Machine)
    (value : Word) (raised : BitVec 5) : Prop where
  memory : final.mem = (patchWord before (p.physical c.counter) value).mem
  returned : final.regs.get? .PC = some c.back
  status : final.regs.get? .x10 = some 0
  floating : ∃ ctl status, before.regs.get? .fcsr = some ctl ∧ before.regs.get? .mstatus = some status ∧
    final.regs.get? .fcsr =
      some (Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange ctl 7 5 (_get_Fcsr_FRM ctl))
        4 0 (_get_Fcsr_FFLAGS ctl ||| raised)) ∧
    final.regs.get? .mstatus =
      some (Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange status 14 13 3#2) 63 63 1#1)

end Libp2p.BehaviourPenalty.RISCV64
