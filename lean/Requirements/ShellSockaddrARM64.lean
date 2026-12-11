import Models.ShellSockaddrARM64
import Models.VarintLengthARM64
import Reference.ShellRoom

namespace Libp2p.ShellSockaddr.ARM64

open Arm64
open Libp2p.ShellRoom (InBytes)
open Libp2p.VarintLength.ARM64 (patchState)

abbrev Addr := BitVec 64

def addressValue (s : State) : AddressValue :=
  let p := s.readReg64 .x0
  ⟨s.mem.read64 p, s.mem.read64 (p + 8), s.mem.read64 (p + 16), s.mem.read64 (p + 24)⟩

def isIPv6 (s : State) : Bool := (addressValue s).family == 6

def clearNative (m : Memory) (out : Addr) : Memory :=
  (((m.write64 out 0).write64 (out + 8) 0).write64 (out + 16) 0).write64 (out + 24) 0

def nativeBuffer (layout : Layout) (m : Memory) (out : Addr) (a : AddressValue) : Memory :=
  let v6 := a.family == 6
  let cleared := clearNative m out
  let fields := (cleared.write16 out (familyPrefix layout v6)).write16 (out + 2) (networkPort a.port)
  if v6 then (fields.write64 (out + 8) a.lowIP).write64 (out + 16) a.highIP
  else fields.write32 (out + 4) (a.lowIP.setWidth 32)

def referenceMemory (layout : Layout) (s : State) : Memory :=
  (nativeBuffer layout s.mem (s.readReg64 .x1) (addressValue s)).write64
    (s.readReg64 .x2) (resultLength (addressValue s))

def Protected (base : Addr) (s : State) (p : Addr) : Prop :=
  InBytes p base 100 ∨ InBytes p (s.readReg64 .x0) 32 ∨ InBytes p (s.readReg64 .x1) 32 ∨
    InBytes p (s.readReg64 .x2) 8 ∨ InBytes p (s.readReg64 .lr) 4

def Covers (outer : Addr) (size : Nat) (inner : Addr) (width : Nat) : Prop :=
  ∀ i : Fin width, InBytes (inner + BitVec.ofNat 64 i.val) outer size

def Disjoint (a : Addr) (na : Nat) (b : Addr) (nb : Nat) : Prop :=
  ∀ p, InBytes p a na → ¬ InBytes p b nb

structure Entry (layout : Layout) (base : Addr) (s : State) : Prop where
  loaded : HasImage layout base s.mem
  running : s.status = .Running
  pc : s.pc = base
  codeExtent : base.toNat + 100 ≤ 2^64
  inputRead : s.mem.canRead (s.readReg64 .x0) 32 = true
  nativeWrite : s.mem.canWrite (s.readReg64 .x1) 32 = true
  lengthWrite : s.mem.canWrite (s.readReg64 .x2) 8 = true
  inputAligned : (s.readReg64 .x0).toNat % 8 = 0
  nativeAligned : (s.readReg64 .x1).toNat % 8 = 0
  lengthAligned : (s.readReg64 .x2).toNat % 8 = 0
  inputExtent : (s.readReg64 .x0).toNat + 32 ≤ 2^64
  nativeExtent : (s.readReg64 .x1).toNat + 32 ≤ 2^64
  lengthExtent : (s.readReg64 .x2).toNat + 8 ≤ 2^64
  nativeInput : Disjoint (s.readReg64 .x1) 32 (s.readReg64 .x0) 32
  lengthInput : Disjoint (s.readReg64 .x2) 8 (s.readReg64 .x0) 32
  nativeLength : Disjoint (s.readReg64 .x1) 32 (s.readReg64 .x2) 8
  nativeCode : Disjoint (s.readReg64 .x1) 32 base 100
  lengthCode : Disjoint (s.readReg64 .x2) 8 base 100
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  nativeReturn : Disjoint (s.readReg64 .x1) 32 (s.readReg64 .lr) 4
  lengthReturn : Disjoint (s.readReg64 .x2) 8 (s.readReg64 .lr) 4
  returnOutside : ∀ i : Fin 25, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
  stackAligned : s.sp.toNat % 16 = 0

structure MemoryAccess where
  write : Bool
  address : Addr
  width : Nat

abbrev Access := Addr × List MemoryAccess

def observe (s : State) (inst : Instr) : Access :=
  let offset mode := (evalAddrMode s mode).1
  let pair mode write := [⟨write, offset mode, 8⟩, ⟨write, offset mode + 8, 8⟩]
  (s.pc, match inst with
    | .ldr _ width _ _ mode => [⟨false, offset mode, width.bytes⟩]
    | .str width _ mode => [⟨true, offset mode, width.bytes⟩]
    | .ldp .W64 false _ _ mode => pair mode false
    | .stp .W64 _ _ mode => pair mode true
    | _ => [])

def accessGranted (s : State) (inst : Instr) : Prop :=
  (observe s inst).2.all (fun e =>
    if e.write then s.mem.canWrite e.address e.width else s.mem.canRead e.address e.width) = true

def eventAt (base input output length : Addr) (site : Nat) : Access :=
  let read off n : MemoryAccess := ⟨false, input + off, n⟩
  let write off n : MemoryAccess := ⟨true, output + off, n⟩
  (base + BitVec.ofNat 64 (4 * site), match site with
    | 0 => [read 0 8]
    | 1 => [read 8 8]
    | 3 => [write 0 8, write 8 8]
    | 4 => [write 16 8, write 24 8]
    | 8 | 17 => [write 0 2]
    | 9 | 18 => [write 2 2]
    | 10 => [read 16 4]
    | 11 => [write 4 4]
    | 13 | 22 => [⟨true, length, 8⟩]
    | 19 => [read 16 8, read 24 8]
    | 20 => [write 8 8, write 16 8]
    | _ => [])

def callTrace (base : Addr) (s : State) : List Access :=
  (path (isIPv6 s)).map (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2))

inductive ObservedStep (layout : Layout) (p : Program) : State → State → Access → Prop
  | exec {s : State} {i : Instr} (running : s.status = .Running)
      (fetched : p.fetchMem s.mem s.pc = some i) (leaf : i ∈ instructions layout)
      (grant : accessGranted s i) : ObservedStep layout p s (p.evalInst i s) (observe s i)

inductive Retires (layout : Layout) (p : Program) : List Access → State → State → Prop
  | done (s : State) : Retires layout p [] s s
  | next {event trace initial after final} : ObservedStep layout p initial after event →
      Retires layout p trace after final → Retires layout p (event :: trace) initial final

def EventSeparate (event : Access) (p : Addr) : Prop :=
  (∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ p) ∧
    ∀ e ∈ event.2, ∀ i : Fin e.width, e.address + BitVec.ofNat 64 i.val ≠ p

inductive Interleaves (layout : Layout) (p : Program) : List Access → State → State → Prop
  | done (s : State) : Interleaves layout p [] s s
  | cpu {event trace initial after final} : ObservedStep layout p initial after event →
      Interleaves layout p trace after final → Interleaves layout p (event :: trace) initial final
  | peer {trace initial final} (address : Addr) (byte : BitVec 8)
      (separation : ∀ event ∈ trace, EventSeparate event address) :
      Interleaves layout p trace (patchState initial address byte) final →
      Interleaves layout p trace initial final

end Libp2p.ShellSockaddr.ARM64
