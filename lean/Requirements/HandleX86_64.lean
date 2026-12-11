import Models.HandleX86_64
import Models.YamuxHeaderX86_64Trace

namespace Libp2p.Handle.X86_64
open X86

open Libp2p.Slot (recordOffset)

def offset (pick : Selection extent) : Val :=
  BitVec.ofNat 64 (recordOffset pick.table pick.index)

def header (s : Cpu) (pick : Selection extent) : Val :=
  s.mem.readSize .d (s.regs.rdi + offset pick)

def result (s : Cpu) (pick : Selection extent) : Val := expected pick ((header s pick).setWidth 32)

def referenceMemory (s : Cpu) (pick : Selection extent) : Mem :=
  s.mem.writeSize .q s.regs.rdx (result s pick)

def InBytes (address start : Val) (width : Nat) : Prop :=
  ∃ i : Fin width, address = start + BitVec.ofNat 64 i.val

structure Entry (base : Val) (s : Cpu) (extent : Nat) (pick : Selection extent) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  stateAligned : s.regs.rdi.toNat % 8 = 0
  descriptorAligned : s.regs.rsi.toNat % 8 = 0
  outputAligned : s.regs.rdx.toNat % 8 = 0
  stateReadable : ∀ i : Fin extent, canonical (s.regs.rdi + BitVec.ofNat 64 i.val) = true
  descriptorReadable : ∀ i : Fin 24, canonical (s.regs.rsi + BitVec.ofNat 64 i.val) = true
  outputWritable : ∀ i : Fin 8, canonical (s.regs.rdx + BitVec.ofNat 64 i.val) = true
  stackReadable : ∀ i : Fin 8, canonical (s.regs.rsp + BitVec.ofNat 64 i.val) = true
  stateExtent : s.regs.rdi.toNat + extent ≤ 2^64
  descriptorExtent : s.regs.rsi.toNat + 24 ≤ 2^64
  outputExtent : s.regs.rdx.toNat + 8 ≤ 2^64
  stackAligned : s.regs.rsp.toNat % 16 = 8
  descriptor0 : s.mem.readSize .q s.regs.rsi = offset pick
  descriptor1 : s.mem.readSize .q (s.regs.rsi + 8) = BitVec.ofNat 64 pick.table.start
  descriptor2 : s.mem.readSize .q (s.regs.rsi + 16) = BitVec.ofNat 64 (scale pick.table.kind)
  outputSeparate : ∀ a, InBytes a s.regs.rdx 8 →
    ¬InBytes a s.regs.rdi extent ∧ ¬InBytes a s.regs.rsi 24
  stackSeparate : ∀ i j : Fin 8,
    s.regs.rdx + BitVec.ofNat 64 i.val ≠ s.regs.rsp + BitVec.ofNat 64 j.val
  codeSeparate : ∀ i : Fin 8, ∀ j : Fin image.length,
    s.regs.rdx + BitVec.ofNat 64 i.val ≠ base + BitVec.ofNat 64 j.val
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ∀ off ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off

abbrev Event := Val × List (Bool × Val × Nat)

def observation (s : Cpu) (inst : Instr) : Event :=
  let nextPC := s.rip + BitVec.ofNat 64 inst.len
  (s.rip, match inst.op with
    | .bin _ size _ src | .imulr size _ src _ =>
      YamuxHeader.X86_64.operandAccess false size s nextPC src
    | _ => YamuxHeader.X86_64.candidateDataAccess inst s)

def expect (base : Val) (s : Cpu) (pick : Selection extent) (site : Nat) : Event :=
  (base + BitVec.ofNat 64 offsets[site]!, match site with
    | 0 => [(false, s.regs.rsi, 8)]
    | 2 => [(false, s.regs.rsi + 8, 8)]
    | 3 => [(false, s.regs.rsi + 16, 8)]
    | 6 => [(false, s.regs.rdi + offset pick, 4)]
    | 9 => [(true, s.regs.rdx, 8)]
    | 11 => [(false, s.regs.rsp, 8)]
    | _ => [])

def trace (base : Val) (s : Cpu) (pick : Selection extent) : List Event :=
  (List.range 12).map (expect base s pick)

inductive ObservedStep (base : Val) : Cpu → Cpu → Event → Prop
  | exec {s : Cpu} (i : Fin instructions.length) (running : s.ms = none)
      (fetched : fetch base s = some instructions[i.val]) :
      ObservedStep base s (step instructions[i.val] s) (observation s instructions[i.val])

inductive Retires (base : Val) : List Event → Cpu → Cpu → Prop
  | done (s : Cpu) : Retires base [] s s
  | next {event trace s t final} : ObservedStep base s t event →
      Retires base trace t final → Retires base (event :: trace) s final

inductive Interleaves (base : Val) : List Event → Cpu → Cpu → Prop
  | done (s : Cpu) : Interleaves base [] s s
  | cpu {event trace s t final} : ObservedStep base s t event →
      Interleaves base trace t final → Interleaves base (event :: trace) s final
  | peer {trace s final} (address : Val) (byte : BitVec 8) :
      Interleaves base trace {s with mem := s.mem.write address byte} final →
      Interleaves base trace s final

end Libp2p.Handle.X86_64
