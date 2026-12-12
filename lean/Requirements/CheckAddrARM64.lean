import Models.CheckAddrARM64
import Models.VarintLengthARM64

namespace Libp2p.CheckAddr.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (patchState)

abbrev Addr := BitVec 64

def field (s : State) (offset : Nat) : Addr := s.readReg64 .x0 + BitVec.ofNat 64 offset
def familyWord (s : State) : Addr := s.mem.read64 (field s familyOffset)
def portWord (s : State) : Addr := s.mem.read64 (field s portOffset)
def referenceStatus (s : State) : Addr := status (familyWord s) (portWord s)

def InAddress (s : State) (a : Addr) : Prop :=
  ∃ i < addressBytes, a = field s i

structure Entry (base : Addr) (s : State) : Prop where
  loaded : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base
  addressSpan : (s.readReg64 .x0).toNat + addressBytes ≤ 2^64
  addressReadable : ∀ i < addressBytes, s.mem.canRead (field s i) 1 = true
  familyReadable : s.mem.canRead (field s familyOffset) 8 = true
  portReadable : s.mem.canRead (field s portOffset) 8 = true
  aligned : (s.readReg64 .x0).toNat % alignment = 0
  returnOutside : ∀ i : Fin 10, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
  stackAligned : s.sp.toNat % 16 = 0

def path : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

abbrev Access := BitVec 64 × Option (BitVec 64 × Nat)

def observe (s : State) (i : Instr) : Access :=
  (s.pc, match i with
    | .ldr _ width _ _ mode | .str width _ mode => some ((evalAddrMode s mode).1, width.bytes)
    | _ => none)

def accessGranted (s : State) (i : Instr) : Prop :=
  match i with
  | .ldr _ width _ _ mode => s.mem.canRead (evalAddrMode s mode).1 width.bytes = true
  | .str width _ mode => s.mem.canWrite (evalAddrMode s mode).1 width.bytes = true
  | _ => True

def eventAt (base address : Addr) (site : Nat) : Access :=
  (base + BitVec.ofNat 64 (4 * site), match site with
    | 0 => some (address, 8)
    | 1 => some (address + 8#64, 8)
    | _ => none)

def callTrace (base : Addr) (s : State) : List Access :=
  path.map (eventAt base (s.readReg64 .x0))

inductive ObservedStep (p : Program) : State → State → Access → Prop
  | exec {s : State} {i : Instr} (running : s.status = .Running)
      (fetched : p.fetchMem s.mem s.pc = some i) (leaf : i ∈ instructions)
      (grant : accessGranted s i) : ObservedStep p s (p.evalInst i s) (observe s i)

inductive Retires (p : Program) : List Access → State → State → Prop
  | done (s : State) : Retires p [] s s
  | next {event trace initial after final} : ObservedStep p initial after event →
      Retires p trace after final → Retires p (event :: trace) initial final

inductive Interleaves (p : Program) : List Access → State → State → Prop
  | done (s : State) : Interleaves p [] s s
  | cpu {event trace initial after final} : ObservedStep p initial after event →
      Interleaves p trace after final → Interleaves p (event :: trace) initial final
  | peer {trace initial final} (address : BitVec 64) (byte : BitVec 8)
      (code : ∀ event ∈ trace, ∀ i : Fin 4, event.1 + BitVec.ofNat 64 i.val ≠ address)
      (data : ∀ event ∈ trace, ∀ p n, event.2 = some (p, n) →
        ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ address) :
      Interleaves p trace (patchState initial address byte) final →
      Interleaves p trace initial final

end Libp2p.CheckAddr.ARM64
