import Models.SeenDeliveredARM64
import Models.VarintLengthARM64

namespace Libp2p.SeenDelivered.ARM64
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

def TableAt (memory : Memory) (address : Word) : List (BitVec 16) → Prop
  | [] => True
  | entry :: rest =>
    (memory.read16 address) = entry ∧
    memory.canRead address 2 = true ∧ TableAt memory (address + 2) rest

def Contains (start : Word) (length : Nat) (p : Word) : Prop :=
  ∃ i : Fin length, p = start + BitVec.ofNat 64 i.val

structure CallBoundary (base : Word) (s : State) (entries : List (BitVec 16)) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 56 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  layout : Geometry (s.readReg64 .x0).toNat (s.readReg64 .x1).toNat
    (s.readReg64 .x2).toNat entries.length
  ownsRecords : TableAt s.mem (s.readReg64 .x1) entries
  countHeader : s.mem.read64 (s.readReg64 .x0 + 8) = BitVec.ofNat 64 entries.length
  readPeer : s.mem.canRead (s.readReg64 .x0) 8 = true
  readCount : s.mem.canRead (s.readReg64 .x0 + 8) 8 = true
  writeResult : s.mem.canWrite (s.readReg64 .x2) 8 = true
  separateCode : ∀ (i : Fin 14) (j : Fin 4) (k : Fin 8),
    base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠
      s.readReg64 .x2 + BitVec.ofNat 64 k.val
  resultOutsideReturn : ∀ k : Fin 8, ¬ Contains (s.readReg64 .lr) 4
    (s.readReg64 .x2 + BitVec.ofNat 64 k.val)
  returnOutsideLeaf : ∀ i : Fin 14, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  stackAlignment : s.sp.toNat % 16 = 0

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
  | retire {s : State} (site : Fin 14)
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

def scanSites (peer : Word) : List (BitVec 16) → List Nat
  | [] => [2, 11, 12, 13]
  | slot :: rest =>
    if slot.zeroExtend 64 = peer then [2, 3, 4, 5, 8, 9, 10, 12, 13]
    else [2, 3, 4, 5, 6, 7] ++ scanSites peer rest

def projected (base query output : Word) : Nat → Word → Observation
  | site, table =>
    (base + BitVec.ofNat 64 (4 * site),
      if site = 0 then [.read (query + 8) 8]
      else if site = 1 then [.read query 8]
      else if site = 3 then [.read table 2]
      else if site = 9 ∨ site = 11 then [.write output 8]
      else [])

def projectedPath (base query output : Word) : Word → List Nat → List Observation
  | _, [] => []
  | table, site :: path =>
    projected base query output site table ::
      projectedPath base query output (if site = 3 then table + 2 else table) path

def events (base : Word) (s : State) (entries : List (BitVec 16)) : List Observation :=
  let query := s.readReg64 .x0
  projectedPath base query (s.readReg64 .x2) (s.readReg64 .x1)
    (0 :: 1 :: scanSites (s.mem.read64 query) entries)

end Libp2p.SeenDelivered.ARM64
