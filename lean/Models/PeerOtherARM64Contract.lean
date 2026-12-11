import Models.PeerOtherARM64
import Models.VarintLengthARM64

namespace Libp2p.PeerOther.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (patchState)

abbrev permitted (s : State) : Instr → Prop
  | .ldr _ width _ _ mode => s.mem.canRead (evalAddrMode s mode).1 width.bytes = true
  | .ldp .W64 false _ _ mode =>
    let addr := (evalAddrMode s mode).1
    s.mem.canRead addr 8 = true ∧ s.mem.canRead (addr + 8) 8 = true
  | .str width _ mode => s.mem.canWrite (evalAddrMode s mode).1 width.bytes = true
  | _ => True

abbrev Word := BitVec 64

def loadedEntry (memory : Memory) (state : Word) (offset : Nat) : Entry :=
  let p := state + BitVec.ofNat 64 offset
  ⟨memory.read32 (p + 4#64), memory.read64 (p + 16#64)⟩

def TableAt (memory : Memory) (state : Word) (cursor : Nat) : List Entry → Prop
  | [] => True
  | entry :: rest =>
    let p := state + BitVec.ofNat 64 cursor
    loadedEntry memory state cursor = entry ∧
    memory.canRead (p + 4#64) 4 = true ∧
    memory.canRead (p + 16#64) 8 = true ∧
    TableAt memory state (cursor + stride) rest

def Contains (start : Word) (length : Nat) (p : Word) : Prop :=
  ∃ i : Fin length, p = start + BitVec.ofNat 64 i.val

structure CallBoundary (base : Word) (s : State) (extent table excluded : Nat)
    (entries : List Entry) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 84 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  layout : Geometry (s.readReg64 .x0).toNat extent table entries.length
  excludedInTable : ∃ i < entries.length, excluded = table + i * stride
  ownsRecords : TableAt s.mem (s.readReg64 .x0) table entries
  tableHeader : s.mem.read64 (s.readReg64 .x0 + 1296#64) = BitVec.ofNat 64 table
  countHeader : s.mem.read64 (s.readReg64 .x0 + 1304#64) = BitVec.ofNat 64 entries.length
  readTableHeader : s.mem.canRead (s.readReg64 .x0 + 1296#64) 8 = true
  readCountHeader : s.mem.canRead (s.readReg64 .x0 + 1304#64) 8 = true
  readPeer : s.mem.canRead (s.readReg64 .x1) 8 = true
  readExcluded : s.mem.canRead (s.readReg64 .x1 + 8#64) 8 = true
  excludeHeader : s.mem.read64 (s.readReg64 .x1 + 8#64) = BitVec.ofNat 64 excluded
  writeResult : s.mem.canWrite (s.readReg64 .x2) 8 = true
  separateCode : ∀ (i : Fin 21) (j : Fin 4) (k : Fin 8),
    base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠
      s.readReg64 .x2 + BitVec.ofNat 64 k.val
  resultOutsideState : ∀ k : Fin 8, ¬ Contains (s.readReg64 .x0) extent
    (s.readReg64 .x2 + BitVec.ofNat 64 k.val)
  resultOutsideQuery : ∀ k : Fin 8, ¬ Contains (s.readReg64 .x1) 16
    (s.readReg64 .x2 + BitVec.ofNat 64 k.val)
  resultOutsideReturn : ∀ k : Fin 8, ¬ Contains (s.readReg64 .lr) 4
    (s.readReg64 .x2 + BitVec.ofNat 64 k.val)
  returnOutsideLeaf : ∀ i : Fin 21, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  stateAlignment : (s.readReg64 .x0).toNat % 8 = 0
  queryExtent : (s.readReg64 .x1).toNat + 16 ≤ 2^64
  resultExtent : (s.readReg64 .x2).toNat + 8 ≤ 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  queryAlignment : (s.readReg64 .x1).toNat % 8 = 0
  resultAlignment : (s.readReg64 .x2).toNat % 8 = 0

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
  | retire {s : State} (site : Fin 21)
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

def scanEvent (base state cursor : Word) (site : Nat) : Observation :=
  (base + BitVec.ofNat 64 (4 * site),
    if site = 7 then [.read (state + cursor + 4#64) 4]
    else if site = 10 then [.read (state + cursor + 16#64) 8]
    else [])

def segmentSites (key : Word) (exclude cursor : Nat) (entry : Entry) : List Nat :=
  if cursor = exclude then [3,4,5,14,15,16]
  else if entry.phase ≠ 6#32 then [3,4,5,6,7,8,9,14,15,16]
  else if entry.peer ≠ key then [3,4,5,6,7,8,9,10,11,12,14,15,16]
  else [3,4,5,6,7,8,9,10,11,12,13]

def referenceTrace (base state key : Word) (exclude cursor : Nat) : List Entry → List Observation
  | [] => [scanEvent base state (BitVec.ofNat 64 cursor) 3,
      scanEvent base state (BitVec.ofNat 64 cursor) 17]
  | entry :: rest =>
    let events := (segmentSites key exclude cursor entry).map (scanEvent base state (BitVec.ofNat 64 cursor))
    if qualifies key exclude cursor entry then events
    else events ++ referenceTrace base state key exclude (cursor + stride) rest

def setupObservations (base state query : Word) : List Observation :=
  [(base, [.read (state + 1296#64) 8]),
    (base + 4#64, [.read (state + 1304#64) 8]),
    (base + 8#64, [.read query 8, .read (query + 8#64) 8])]

def returnObservations (base output : Word) : List Observation :=
  [(base + 72#64, [.write output 8]), (base + 76#64, []), (base + 80#64, [])]

def publicObservations (base state query output key : Word) (excluded table : Nat)
    (entries : List Entry) : List Observation :=
  setupObservations base state query ++ referenceTrace base state key excluded table entries ++
    returnObservations base output

end Libp2p.PeerOther.ARM64
