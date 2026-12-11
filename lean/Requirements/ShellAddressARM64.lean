import Models.ShellAddressARM64
import Requirements.ShellSockaddrARM64

namespace Libp2p.ShellAddress.ARM64
open Arm64
open ShellSockaddr (Layout AddressValue)
open ShellSockaddr.ARM64 (Addr Access observe accessGranted Covers Disjoint EventSeparate)
open ShellRoom (InBytes)
open VarintLength.ARM64 (patchState)

def nativeExtent (s : State) : Nat :=
  (s.mem.read32 (s.readReg64 .x1)).toNat

def value (s : State) : NativeValue :=
  let input := s.readReg64 .x0
  ⟨s.mem.read32 (s.readReg64 .x1), s.mem.read16 input, s.mem.read16 (input + 2),
    s.mem.read32 (input + 4), s.mem.read64 (input + 8), s.mem.read64 (input + 16)⟩

def encode (m : Memory) (out : Addr) (adr : AddressValue) : Memory :=
  (((m.write64 out adr.family).write64 (out + 8) adr.port).write64 (out + 16) adr.lowIP).write64 (out + 24) adr.highIP

def resultMemory (layout : Layout) (s : State) : Memory :=
  match reference layout (value s) with
  | some adr => encode s.mem (s.readReg64 .x2) adr
  | none => s.mem

def Protected (base : Addr) (s : State) (p : Addr) : Prop :=
  InBytes p base 132 ∨ InBytes p (s.readReg64 .x0) (nativeExtent s) ∨ InBytes p (s.readReg64 .x1) 4 ∨
    InBytes p (s.readReg64 .x2) 32 ∨ InBytes p (s.readReg64 .lr) 4

structure Entry (layout : Layout) (base : Addr) (s : State) : Prop where
  loaded : HasImage layout base s.mem
  running : s.status = .Running
  pc : s.pc = base
  codeExtent : base.toNat + 132 ≤ 2^64
  sourceRead : s.mem.canRead (s.readReg64 .x0) (nativeExtent s) = true
  extentRead : s.mem.canRead (s.readReg64 .x1) 4 = true
  outputWrite : s.mem.canWrite (s.readReg64 .x2) 32 = true
  sourceAligned : (s.readReg64 .x0).toNat % 8 = 0
  extentAligned : (s.readReg64 .x1).toNat % 8 = 0
  outputAligned : (s.readReg64 .x2).toNat % 8 = 0
  sourceExtent : (s.readReg64 .x0).toNat + nativeExtent s ≤ 2^64
  lengthExtent : (s.readReg64 .x1).toNat + 4 ≤ 2^64
  outputExtent : (s.readReg64 .x2).toNat + 32 ≤ 2^64
  outputSource : Disjoint (s.readReg64 .x2) 32 (s.readReg64 .x0) (nativeExtent s)
  outputLength : Disjoint (s.readReg64 .x2) 32 (s.readReg64 .x1) 4
  outputCode : Disjoint (s.readReg64 .x2) 32 base 132
  outputReturn : Disjoint (s.readReg64 .x2) 32 (s.readReg64 .lr) 4
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnOutside : ∀ i : Fin 33, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
  stackAligned : s.sp.toNat % 16 = 0

def eventAt (base input length output : Addr) (site : Nat) : Access :=
  let read off n : ShellSockaddr.ARM64.MemoryAccess := ⟨false, input + off, n⟩
  let write off n : ShellSockaddr.ARM64.MemoryAccess := ⟨true, output + off, n⟩
  (base + BitVec.ofNat 64 (4 * site), match site with
    | 0 => [⟨false, length, 4⟩]
    | 5 | 16 => [read 0 2]
    | 9 => [read 8 8, read 16 8]
    | 20 => [read 4 4]
    | 25 => [read 2 2]
    | 27 => [write 0 8, write 8 8]
    | 28 => [write 16 8, write 24 8]
    | _ => [])

def traceEvents (base : Addr) (s : State) (sites : List Nat) : List Access :=
  sites.map (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2))

def callTrace (layout : Layout) (base : Addr) (s : State) : List Access :=
  traceEvents base s (path (classify layout (value s)))

inductive ObservedStep (layout : Layout) (p : Program) : State → State → Access → Prop
  | exec {s : State} {i : Instr} (running : s.status = .Running)
      (fetched : p.fetchMem s.mem s.pc = some i) (leaf : i ∈ instructions layout)
      (grant : accessGranted s i) : ObservedStep layout p s (p.evalInst i s) (observe s i)

inductive Retires (layout : Layout) (p : Program) : List Access → State → State → Prop
  | done (s : State) : Retires layout p [] s s
  | next {event trace initial after final} : ObservedStep layout p initial after event →
      Retires layout p trace after final → Retires layout p (event :: trace) initial final

inductive Interleaves (layout : Layout) (p : Program) : List Access → State → State → Prop
  | done (s : State) : Interleaves layout p [] s s
  | cpu {event trace initial after final} : ObservedStep layout p initial after event →
      Interleaves layout p trace after final → Interleaves layout p (event :: trace) initial final
  | peer {trace initial final} (address : Addr) (byte : BitVec 8)
      (separation : ∀ event ∈ trace, EventSeparate event address) :
      Interleaves layout p trace (patchState initial address byte) final →
      Interleaves layout p trace initial final

end Libp2p.ShellAddress.ARM64
