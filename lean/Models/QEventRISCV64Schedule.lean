import Requirements.QEventRISCV64
import Proofs.VarintLengthRISCV64Concurrency

namespace Libp2p.QEvent.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchByte applyPeerWrites patchWord)

def resultState (c : Call) (p : Placement) (s : Machine) : Machine :=
  match reference c.request with
  | none => s
  | some change =>
    let count := patchWord s (p.physical (c.atState 16)) (BitVec.ofNat 64 change.newCount)
    let last := patchWord count (p.physical (c.atState c.request.last)) 0
    let sized := patchWord last (p.physical (c.atState change.offset)) change.size
    let tagged := patchWord sized (p.physical (c.atState (change.offset + 8))) change.kind
    patchWord tagged (p.physical c.output) (BitVec.ofNat 64 change.offset)

def PeerSafe (c : Call) (p : Placement) (peer : Address) : Prop :=
  p.ordinary peer ∧
  (∀ i < executableExtent, p.physical (c.base + BitVec.ofNat 64 i) ≠ peer) ∧
  (∀ i < 8, peer ≠ p.physical c.output + BitVec.ofNat 64 i) ∧
  (∀ i < 2, p.physical (c.stop + BitVec.ofNat 64 i) ≠ peer) ∧
  (∀ i < c.request.header.size.toNat, p.physical (c.state + BitVec.ofNat 64 i) ≠ peer) ∧
  (∀ i < 16, p.physical (c.input + BitVec.ofNat 64 i) ≠ peer)

structure Step (base stop : Address) (event : Observation) (before after : Machine) : Prop where
  site : ∃ site ∈ sites,
    before.regs.get? .PC ≠ some stop ∧
    before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset) ∧
    (fetch ()).run before = .ok (Encoding.fetchResult site.encoding) before ∧
    site.encoding.decode.run before = .ok site.instr before ∧
    (retireDecoded site.encoding.width site.instr).run before = .ok true after ∧
    event = observe base site before

inductive ClosedExecution (base stop : Address) (safe : Address → Prop) :
    Machine → List Observation → Machine → Prop
  | done (s : Machine) (returned : s.regs.get? .PC = some stop) :
      ClosedExecution base stop safe s [] s
  | next {s t u : Machine} {event : Observation} {events : List Observation}
      (step : ∀ writes, (∀ w ∈ writes, safe w.1) →
        Step base stop event (applyPeerWrites s writes) (applyPeerWrites t writes))
      (rest : ClosedExecution base stop safe t events u) :
      ClosedExecution base stop safe s (event :: events) u

inductive Interleaves (base stop : Address) (safe : Address → Prop) :
    Machine → List Observation → Machine → Prop
  | done (s : Machine) (returned : s.regs.get? .PC = some stop) :
      Interleaves base stop safe s [] s
  | cpu {s t u : Machine} {event : Observation} {events : List Observation}
      (step : Step base stop event s t) (rest : Interleaves base stop safe t events u) :
      Interleaves base stop safe s (event :: events) u
  | peer {s t : Machine} {events : List Observation} (a : Address) (b : BitVec 8)
      (allowed : safe a) (rest : Interleaves base stop safe (patchByte s a b) events t) :
      Interleaves base stop safe s events t

end Libp2p.QEvent.RISCV64
