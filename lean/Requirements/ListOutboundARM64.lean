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

end Libp2p.ListOutbound.ARM64
