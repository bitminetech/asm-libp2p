import Models.ListOutboundARM64

namespace Libp2p.ListOutbound.ARM64

open Arm64

abbrev Address := BitVec 64
abbrev Site := Fin 11

def atSite (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 (4 * i.val)
def indexWord (s : State) : Address := s.mem.read64 (s.readReg64 .x1)
def listCell (s : State) : Address := s.readReg64 .x0 + (indexWord s <<< (2 : Nat))
def peerNumber (s : State) : Address := (s.mem.read32 (listCell s)).setWidth 64
def tableField (s : State) : Address := s.readReg64 x2 + 1328
def tableStart (s : State) : Address := s.mem.read64 (tableField s)
def tableCount (s : State) : Nat := (s.mem.read64 (tableField s + 8)).toNat
def stateBytes (s : State) : Nat := (s.mem.read64 (s.readReg64 x2)).toNat
def flagsAddress (s : State) : Address :=
  s.readReg64 x2 + tableStart s + peerNumber s * 184 + 72
def resultWord (s : State) : Address := outcome (outbound (s.mem.read64 (flagsAddress s)))
def resultMemory (s : State) : Memory := s.mem.write64 (s.readReg64 x3) (resultWord s)

def Span (base : Address) (n : Nat) (a : Address) : Prop :=
  ∃ i < n, a = base + BitVec.ofNat 64 i

structure Entry (base : Address) (listCount listBytes : Nat) (s : State) : Prop where
  loaded : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base
  layout : Layout listCount listBytes (stateBytes s) (tableStart s).toNat (tableCount s)
    (indexWord s).toNat (peerNumber s).toNat
  listSpan : (s.readReg64 .x0).toNat + listBytes ≤ 2^64
  stateSpan : (s.readReg64 x2).toNat + stateBytes s ≤ 2^64
  indexSpan : (s.readReg64 .x1).toNat + 8 ≤ 2^64
  outputSpan : (s.readReg64 x3).toNat + 8 ≤ 2^64
  indexReadable : s.mem.canRead (s.readReg64 .x1) 8 = true
  listReadable : s.mem.canRead (listCell s) 4 = true
  tableReadable : s.mem.canRead (tableField s) 8 = true
  flagsReadable : s.mem.canRead (flagsAddress s) 8 = true
  outputWritable : s.mem.canWrite (s.readReg64 x3) 8 = true
  aligned : ∀ r ∈ [.x0, .x1, x2, x3], (s.readReg64 r).toNat % 8 = 0
  separate : ∀ a, Span (s.readReg64 x3) 8 a →
    ¬(Span (s.readReg64 .x0) listBytes a ∨ Span (s.readReg64 .x1) 8 a ∨
      Span (s.readReg64 x2) (stateBytes s) a ∨ Span base 44 a)
  returnOutside : ∀ i : Site, s.readReg64 .lr ≠ atSite base i
  stackAligned : s.sp.toNat % 16 = 0

structure DataAccess where
  address : Address
  size : Nat
  writes : Bool

abbrev Access := Address × Option DataAccess

def observe (s : State) (inst : Instr) : Access :=
  (s.pc, match inst with
    | .ldr _ width _ _ mode => some ⟨(evalAddrMode s mode).1, width.bytes, false⟩
    | .str width _ mode => some ⟨(evalAddrMode s mode).1, width.bytes, true⟩
    | _ => none)

def granted (s : State) : Instr → Prop
  | .ldr _ width _ _ mode => s.mem.canRead (evalAddrMode s mode).1 width.bytes = true
  | .str width _ mode => s.mem.canWrite (evalAddrMode s mode).1 width.bytes = true
  | _ => True

def eventAt (base : Address) (s : State) (i : Site) : Access :=
  (atSite base i, match i.val with
    | 0 => some ⟨s.readReg64 .x1, 8, false⟩
    | 1 => some ⟨listCell s, 4, false⟩
    | 2 => some ⟨tableField s, 8, false⟩
    | 6 => some ⟨flagsAddress s, 8, false⟩
    | 8 => some ⟨s.readReg64 x3, 8, true⟩
    | _ => none)

def callTrace (base : Address) (s : State) : List Access :=
  (List.finRange 11).map (eventAt base s)

inductive FetchedTrace (base : Address) : List Access → State → State → Prop where
  | done (s : State) : FetchedTrace base [] s s
  | step {site : Site} {s t u : State} {trace : List Access}
      (loaded : (program base).fetchMem s.mem s.pc = some instructions[site.val]!)
      (running : s.status = .Running)
      (allowed : granted s instructions[site.val]!)
      (effect : (program base).evalInst instructions[site.val]! s = t)
      (tail : FetchedTrace base trace t u) :
      FetchedTrace base (observe s instructions[site.val]! :: trace) s u

abbrev PeerWrite := Address × BitVec 8

def patchState (s : State) (p : Address) (v : BitVec 8) : State :=
  s.setMem (s.mem.write8 p v)

def applyWrites (s : State) (writes : List PeerWrite) : State :=
  writes.foldl (fun t w => patchState t w.1 w.2) s

def CodeApart (a : Address) (trace : List Access) : Prop :=
  ∀ event ∈ trace, ∀ i : Fin 4, event.1 + BitVec.ofNat 64 i.val ≠ a

def DataApart (a : Address) (trace : List Access) : Prop :=
  ∀ event ∈ trace, ∀ access, event.2 = some access →
    ∀ i : Fin access.size, access.address + BitVec.ofNat 64 i.val ≠ a

inductive Interleaves (base : Address) : List Access → State → State → Prop where
  | done (s : State) : Interleaves base [] s s
  | cpu {s t u event rest} : FetchedTrace base [event] s t →
      Interleaves base rest t u → Interleaves base (event :: rest) s u
  | peer {s t trace} (address : Address) (byte : BitVec 8)
      (code : CodeApart address trace) (data : DataApart address trace)
      (tail : Interleaves base trace (patchState s address byte) t) :
      Interleaves base trace s t

end Libp2p.ListOutbound.ARM64
