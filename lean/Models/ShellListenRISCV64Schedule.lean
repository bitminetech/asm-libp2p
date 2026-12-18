import Models.ShellListenRISCV64Contract
import Proofs.VarintLengthRISCV64Concurrency

namespace Libp2p.ShellListen.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (patchByte applyPeerWrites)

/-- The peer owns only ordinary RAM outside the code, arguments, borrowed stack and return PC. -/
def PeerSafe (p : Placement) (base : Address) (state : Args) (stop : Address)
    (peer : Address) : Prop :=
  p.ordinary peer ∧
  (∀ i < executableExtent, p.physical (base + BitVec.ofNat 64 i) ≠ peer) ∧
  (∀ address width, Borrowed state address width →
    ∀ i < width, p.physical (address + BitVec.ofNat 64 i) ≠ peer) ∧
  (∀ output, Slot state output → ∀ i < 8, peer ≠ p.physical output + BitVec.ofNat 64 i) ∧
  (∀ i < 2, p.physical (stop + BitVec.ofNat 64 i) ≠ peer) ∧
  ¬owned p state peer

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
  | done (s : Machine) (returned : s.regs.get? .PC = some stop ∨ s.regs.get? .PC = some (base+86) ∨ s.regs.get? .PC = some (base+114) ∨ s.regs.get? .PC = some (base+144) ∨ s.regs.get? .PC = some (base+180) ∨ s.regs.get? .PC = some (base+200) ∨ s.regs.get? .PC = some (base+232) ∨ s.regs.get? .PC = some (base+308) ∨ s.regs.get? .PC = some (sockaddrBase base) ∨ s.regs.get? .PC = some (addressBase base)) :
      ClosedExecution base stop safe s [] s
  | next {s t u : Machine} {event : Observation} {events : List Observation}
      (step : ∀ writes, (∀ w ∈ writes, safe w.1) →
        Step base stop event (applyPeerWrites s writes) (applyPeerWrites t writes))
      (rest : ClosedExecution base stop safe t events u) :
      ClosedExecution base stop safe s (event :: events) u

inductive Interleaves (base stop : Address) (safe : Address → Prop) :
    Machine → List Observation → Machine → Prop
  | done (s : Machine) (returned : s.regs.get? .PC = some stop ∨ s.regs.get? .PC = some (base+86) ∨ s.regs.get? .PC = some (base+114) ∨ s.regs.get? .PC = some (base+144) ∨ s.regs.get? .PC = some (base+180) ∨ s.regs.get? .PC = some (base+200) ∨ s.regs.get? .PC = some (base+232) ∨ s.regs.get? .PC = some (base+308) ∨ s.regs.get? .PC = some (sockaddrBase base) ∨ s.regs.get? .PC = some (addressBase base)) :
      Interleaves base stop safe s [] s
  | cpu {s t u : Machine} {event : Observation} {events : List Observation}
      (step : Step base stop event s t) (rest : Interleaves base stop safe t events u) :
      Interleaves base stop safe s (event :: events) u
  | peer {s t : Machine} {events : List Observation} (a : Address) (b : BitVec 8)
      (allowed : safe a) (rest : Interleaves base stop safe (patchByte s a b) events t) :
      Interleaves base stop safe s events t

end Libp2p.ShellListen.RISCV64
