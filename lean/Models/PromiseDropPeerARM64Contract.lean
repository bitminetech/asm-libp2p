import Models.PromiseDropPeerARM64
import Models.VarintLengthARM64
import Models.SeenDeliveredARM64Contract

namespace Libp2p.PromiseDropPeer.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (patchState)

abbrev permitted := SeenDelivered.ARM64.permitted

def sweep (original : Memory) (peer cursor : Word) : Nat → Memory → Memory
  | 0, result => result
  | n + 1, result =>
    sweep original peer (cursor + BitVec.ofNat 64 recordBytes) n
      (if original.read64 cursor = peer then result.write64 cursor vacant else result)

def ScanGrant (base cursor : Word) (n : Nat) (mem : Memory) : Prop :=
  ∀ row < n,
    let address := record cursor row
    mem.canRead address 8 = true ∧ mem.canWrite address 8 = true ∧
    ∀ (i : Fin 15) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠
        address + BitVec.ofNat 64 k.val

def RowsSame (original current : Memory) (cursor : Word) (n : Nat) : Prop :=
  ∀ row < n, current.read64 (record cursor row) = original.read64 (record cursor row)

inductive Access where
  | read (address : Word) (width : Nat)
  | write (address : Word) (width : Nat)
  deriving DecidableEq

def accesses (s : State) : Instr → List Access
  | .ldr _ width _ _ mode => [.read (evalAddrMode s mode).1 width.bytes]
  | .ldp .W64 false _ _ mode =>
    let address := (evalAddrMode s mode).1
    [.read address 8, .read (address + 8) 8]
  | .str width _ mode => [.write (evalAddrMode s mode).1 width.bytes]
  | _ => []

abbrev Observation := Word × List Access

inductive ObservedStep (base : Word) : State → Observation → State → Prop
  | retire {s : State} (site : Fin 15)
      (running : s.status = .Running)
      (fetch : (program base).fetchMem s.mem s.pc = some instructions[site.val])
      (grant : permitted s instructions[site.val]) :
      ObservedStep base s (s.pc, accesses s instructions[site.val])
        ((program base).evalInst instructions[site.val] s)

inductive ObservedRun (base : Word) : State → List Observation → State → Prop
  | done (s : State) : ObservedRun base s [] s
  | next {s u t : State} {event : Observation} {rest : List Observation}
      (current : ObservedStep base s event u)
      (following : ObservedRun base u rest t) :
      ObservedRun base s (event :: rest) t

def Separate (event : Observation) (address : Word) : Prop :=
  (∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ address) ∧
  (∀ p n, Access.read p n ∈ event.2 ∨ Access.write p n ∈ event.2 →
    ∀ j : Fin n, p + BitVec.ofNat 64 j.val ≠ address)

abbrev Write := Word × BitVec 8

def Disjoint (writes : List Write) (events : List Observation) : Prop :=
  ∀ w ∈ writes, ∀ event ∈ events, Separate event w.1

inductive Interleaves (base : Word) : State → List Observation → State → Prop
  | done (s : State) : Interleaves base s [] s
  | cpu {s u t : State} {event : Observation} {rest : List Observation}
      (one : ObservedStep base s event u) (tail : Interleaves base u rest t) :
      Interleaves base s (event :: rest) t
  | peer {s t : State} {events : List Observation} (a : Word) (b : BitVec 8)
      (apart : ∀ event ∈ events, Separate event a)
      (allowed : s.mem.canWrite a 1 = true)
      (later : Interleaves base (patchState s a b) events t) :
      Interleaves base s events t

def event (base : Word) (site : Nat) (access : List Access := []) : Observation :=
  (base + BitVec.ofNat 64 (4 * site), access)

def scanTrace (original : Memory) (base peer cursor : Word) : Nat → List Observation
  | 0 => [event base 5, event base 13, event base 14]
  | n + 1 =>
      [event base 5, event base 6 [.read cursor 8], event base 7, event base 8] ++
      (if original.read64 cursor = peer then [event base 9 [.write cursor 8]] else []) ++
      [event base 10, event base 11, event base 12] ++
      scanTrace original base peer (cursor + BitVec.ofNat 64 recordBytes) n

def entryTrace (base state query : Word) : List Observation :=
  [event base 0 [.read query 8], event base 1 [.read (state + 1440) 8], event base 2,
    event base 3, event base 4]

end Libp2p.PromiseDropPeer.ARM64
