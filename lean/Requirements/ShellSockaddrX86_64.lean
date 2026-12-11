import Models.ShellSockaddrX86_64
import Models.YamuxHeaderX86_64Trace
import Reference.ShellRoom

namespace Libp2p.ShellSockaddr.X86_64
open X86
open Libp2p.ShellRoom (InBytes)

def addressValue (s : Cpu) : AddressValue :=
  let p := s.regs.rdi
  ⟨s.mem.readSize .q p, s.mem.readSize .q (p + 8), s.mem.readSize .q (p + 16), s.mem.readSize .q (p + 24)⟩

def isIPv6 (s : Cpu) : Bool := (addressValue s).family == 6

def clearNative (m : Mem) (p : Val) : Mem :=
  (((m.writeSize .q p 0).writeSize .q (p + 8) 0).writeSize .q (p + 16) 0).writeSize .q (p + 24) 0

def referenceMemory (layout : Layout) (s : Cpu) : Mem :=
  let a := addressValue s
  let p := s.regs.rsi
  let v6 := isIPv6 s
  let cleared := clearNative s.mem p
  let fields := (cleared.writeSize .w p ((familyPrefix layout v6).setWidth 64)).writeSize .w (p + 2)
    ((networkPort a.port).setWidth 64)
  let native := if v6 then (fields.writeSize .q (p + 8) a.lowIP).writeSize .q (p + 16) a.highIP
    else fields.writeSize .d (p + 4) (Value.trunc .d a.lowIP)
  native.writeSize .q s.regs.rdx (resultLength a)

def Output (s : Cpu) (a : Val) : Prop := InBytes a s.regs.rsi 32 ∨ InBytes a s.regs.rdx 8

def ReadOnly (layout : Layout) (base : Val) (s : Cpu) (a : Val) : Prop :=
  InBytes a s.regs.rdi 32 ∨ InBytes a s.regs.rsp 8 ∨ InBytes a base (image layout).length

def EntrySpan (p : Val) (n : Nat) : Prop :=
  p.toNat + n ≤ 2^64 ∧ ∀ i : Fin n, canonical (p + BitVec.ofNat 64 i.val) = true

structure Entry (layout : Layout) (base : Val) (s : Cpu) : Prop where
  loaded : ImageLoaded layout base s.mem
  running : s.ms = none
  pc : s.rip = base
  code : EntrySpan base (image layout).length
  input : EntrySpan s.regs.rdi 32
  native : EntrySpan s.regs.rsi 32
  length : EntrySpan s.regs.rdx 8
  stack : EntrySpan s.regs.rsp 8
  inputAligned : s.regs.rdi.toNat % 8 = 0
  nativeAligned : s.regs.rsi.toNat % 8 = 0
  lengthAligned : s.regs.rdx.toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackPop : s.regs.rsp.toNat + 8 < 2^64
  owned : ∀ a, Output s a → ¬ ReadOnly layout base s a
  disjoint : ∀ a, InBytes a s.regs.rsi 32 → ¬ InBytes a s.regs.rdx 8
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ∀ off ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off

abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access

def observation (s : Cpu) (i : Instr) : Event :=
  (s.rip, YamuxHeader.X86_64.candidateDataAccess i s)

def eventAt (base input output length stack : Val) (site : Nat) : Event :=
  let r off n : Access := (false, input + off, n)
  let w off n : Access := (true, output + off, n)
  (base + BitVec.ofNat 64 offsets[site]!, match site with
    | 0 => [r 0 8]
    | 1 => [r 8 8]
    | 4 => [w 0 8]
    | 5 | 20 => [w 8 8]
    | 6 | 22 => [w 16 8]
    | 7 => [w 24 8]
    | 10 | 17 => [w 0 2]
    | 11 | 18 => [w 2 2]
    | 12 => [r 16 4]
    | 13 => [w 4 4]
    | 14 | 23 => [(true, length, 8)]
    | 16 | 25 => [(false, stack, 8)]
    | 19 => [r 16 8]
    | 21 => [r 24 8]
    | _ => [])

def traceEvents (base : Val) (s : Cpu) (indices : List Nat) : List Event :=
  indices.map (eventAt base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp)

def callTrace (base : Val) (s : Cpu) : List Event := traceEvents base s (path (isIPv6 s))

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

end Libp2p.ShellSockaddr.X86_64
