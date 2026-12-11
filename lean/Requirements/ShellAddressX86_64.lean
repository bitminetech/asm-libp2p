import Models.ShellAddressX86_64
import Models.YamuxHeaderX86_64Trace
import Reference.ShellRoom

namespace Libp2p.ShellAddress.X86_64
open X86
open ShellSockaddr (Layout AddressValue)
open Libp2p.ShellRoom (InBytes)


def value (s : Cpu) : NativeValue :=
  let p := s.regs.rdi
  ⟨(s.mem.readSize .d s.regs.rsi).setWidth 32, (s.mem.readSize .w p).setWidth 16,
    (s.mem.readSize .w (p + 2)).setWidth 16, (s.mem.readSize .d (p + 4)).setWidth 32,
    s.mem.readSize .q (p + 8), s.mem.readSize .q (p + 16)⟩

def nativeExtent (s : Cpu) : Nat := (value s).extent.toNat

def encode (m : Mem) (p : Val) (a : AddressValue) : Mem :=
  (((m.writeSize .q p a.family).writeSize .q (p + 8) a.port).writeSize .q (p + 16) a.lowIP).writeSize .q (p + 24) a.highIP

def resultMemory (layout : Layout) (s : Cpu) : Mem :=
  match reference layout (value s) with
  | some a => encode s.mem s.regs.rdx a
  | none => s.mem

def Output (s : Cpu) (a : Val) : Prop := InBytes a s.regs.rdx 32

def ReadOnly (layout : Layout) (base : Val) (s : Cpu) (a : Val) : Prop :=
  InBytes a s.regs.rdi (nativeExtent s) ∨ InBytes a s.regs.rsi 4 ∨
    InBytes a s.regs.rsp 8 ∨ InBytes a base (image layout).length

def Protected (layout : Layout) (base : Val) (s : Cpu) (a : Val) : Prop :=
  ReadOnly layout base s a ∨ Output s a ∨ InBytes a (s.mem.readSize .q s.regs.rsp) 1

def EntrySpan (p : Val) (n : Nat) : Prop :=
  p.toNat + n ≤ 2^64 ∧ ∀ i : Fin n, canonical (p + BitVec.ofNat 64 i.val) = true

structure Entry (layout : Layout) (base : Val) (s : Cpu) : Prop where
  loaded : ImageLoaded layout base s.mem
  running : s.ms = none
  pc : s.rip = base
  code : EntrySpan base (image layout).length
  input : EntrySpan s.regs.rdi (nativeExtent s)
  length : EntrySpan s.regs.rsi 4
  output : EntrySpan s.regs.rdx 32
  stack : EntrySpan s.regs.rsp 8
  inputAligned : s.regs.rdi.toNat % 8 = 0
  lengthAligned : s.regs.rsi.toNat % 8 = 0
  outputAligned : s.regs.rdx.toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackPop : s.regs.rsp.toNat + 8 < 2^64
  owned : ∀ a, Output s a → ¬ ReadOnly layout base s a
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ∀ off ∈ offsets layout, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off


abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access

def observation (s : Cpu) (i : Instr) : Event :=
  (s.rip, match i.op with
    | .movx _ _ size _ src => YamuxHeader.X86_64.operandAccess false size s (s.rip + BitVec.ofNat 64 i.len) src
    | _ => YamuxHeader.X86_64.candidateDataAccess i s)

def eventAt (layout : Layout) (base input length output stack : Val) (site : Nat) : Event :=
  let r off n : Access := (false, input + off, n)
  let w off : Access := (true, output + off, 8)
  (base + BitVec.ofNat 64 (offsets layout)[site]!, match site with
    | 0 => [(false, length, 4)]
    | 5 | 17 => [r 0 2]
    | 8 => [r 8 8]
    | 9 => [r 16 8]
    | 20 => [r 4 4]
    | 25 => [r 2 2]
    | 27 => [w 0]
    | 28 => [w 8]
    | 29 => [w 16]
    | 30 => [w 24]
    | 32 | 34 => [(false, stack, 8)]
    | _ => [])

def traceEvents (layout : Layout) (base : Val) (s : Cpu) (indices : List Nat) : List Event :=
  indices.map (eventAt layout base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp)

def callTrace (layout : Layout) (base : Val) (s : Cpu) : List Event :=
  traceEvents layout base s (path (classify layout (value s)))

inductive ObservedStep (layout : Layout) (base : Val) : Cpu → Cpu → Event → Prop
  | exec {s : Cpu} {i : Instr} (running : s.ms = none) (fetched : fetch layout base s = some i)
      (leaf : i ∈ instructions layout) : ObservedStep layout base s (step i s) (observation s i)

inductive Retires (layout : Layout) (base : Val) : List Event → Cpu → Cpu → Prop
  | done (s : Cpu) : Retires layout base [] s s
  | next {event trace s t f} : ObservedStep layout base s t event →
      Retires layout base trace t f → Retires layout base (event :: trace) s f

inductive Runs (layout : Layout) (base : Val) : Nat → Cpu → Cpu → Prop
  | done (s : Cpu) : Runs layout base 0 s s
  | next {n s t} {i : Instr} : s.ms = none → fetch layout base s = some i →
      Runs layout base n (step i s) t → Runs layout base (n + 1) s t

def patch (s : Cpu) (a : Val) (b : BitVec 8) : Cpu := {s with mem := s.mem.write a b}

inductive Interleaves (layout : Layout) (base : Val) : List Event → Cpu → Cpu → Prop
  | done (s : Cpu) : Interleaves layout base [] s s
  | cpu {event trace s t f} : ObservedStep layout base s t event →
      Interleaves layout base trace t f → Interleaves layout base (event :: trace) s f
  | peer {trace s f} (a : Val) (b : BitVec 8) :
      Interleaves layout base trace (patch s a b) f → Interleaves layout base trace s f

end Libp2p.ShellAddress.X86_64
