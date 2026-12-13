import Models.EventRoomX86_64
import Requirements.EventRoom
import Models.YamuxHeaderX86_64Trace

namespace Libp2p.EventRoom.X86_64
open X86

def kind (s : Cpu) : Val := s.mem.readSize .q (s.regs.rsi + 8)
def size (s : Cpu) : Val := s.mem.readSize .q s.regs.rsi
def count (s : Cpu) : Val := s.mem.readSize .q (s.regs.rsi + 24)
def stateSize (s : Cpu) : Val := s.mem.readSize .q s.regs.rdi
def tableStart (s : Cpu) : Val := s.mem.readSize .q (s.regs.rdi + 1328)
def peers (s : Cpu) : Val := s.mem.readSize .q (s.regs.rdi + 1336)
def quicOffset (s : Cpu) : Val := s.mem.readSize .q (s.regs.rdi + 1504)
def quicAddress (s : Cpu) : Val := s.regs.rdi + quicOffset s
def quicSize (s : Cpu) : Val := s.mem.readSize .q (quicAddress s)
def quicUsed (s : Cpu) : Val := s.mem.readSize .q (quicAddress s + 16)
def input (s : Cpu) : Input := ⟨(kind s).toNat, (size s).toNat, (count s).toNat,
  (peers s).toNat, (quicSize s).toNat, (quicUsed s).toNat⟩
def result (s : Cpu) : Val := BitVec.ofNat 64 (bytesNeeded (input s))
def referenceMemory (s : Cpu) : Mem := s.mem.writeSize .q s.regs.rdx (result s)
def InBytes (a base : Val) (width : Nat) : Prop := ∃ i : Fin width, a = base + BitVec.ofNat 64 i.val
def InWord (a base : Val) : Prop := InBytes a base 8

structure Entry (base : Val) (s : Cpu) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  inputSpan : ∃ available, Valid available (stateSize s).toNat (tableStart s).toNat
    (quicOffset s).toNat (input s) ∧ s.regs.rsi.toNat + available ≤ 2^64
  stateSpan : s.regs.rdi.toNat + (stateSize s).toNat ≤ 2^64
  codeCanonical : ∀ off ∈ offsets, canonical (base + BitVec.ofNat 64 off) = true
  outputSpan : s.regs.rdx.toNat + 8 ≤ 2^64
  aligned : s.regs.rdi.toNat % 8 = 0 ∧ s.regs.rsi.toNat % 8 = 0 ∧ s.regs.rdx.toNat % 8 = 0
  stateCanonical : ∀ i : Fin (stateSize s).toNat, canonical (s.regs.rdi + BitVec.ofNat 64 i.val) = true
  inputCanonical : ∀ i : Fin (size s).toNat, canonical (s.regs.rsi + BitVec.ofNat 64 i.val) = true
  outputCanonical : ∀ i : Fin 8, canonical (s.regs.rdx + BitVec.ofNat 64 i.val) = true
  stackCanonical : ∀ i : Fin 8, canonical (s.regs.rsp + BitVec.ofNat 64 i.val) = true
  stackAligned : s.regs.rsp.toNat % 16 = 8
  disjoint : ∀ address, InWord address s.regs.rdx →
    ¬ InBytes address s.regs.rdi (stateSize s).toNat ∧ ¬ InBytes address s.regs.rsi (size s).toNat
  outputSeparate : ∀ i : Fin 8, ∀ j : Fin 8,
    s.regs.rdx + BitVec.ofNat 64 i.val ≠ s.regs.rsp + BitVec.ofNat 64 j.val
  codeSeparate : ∀ i : Fin 8, ∀ j : Fin image.length,
    s.regs.rdx + BitVec.ofNat 64 i.val ≠ base + BitVec.ofNat 64 j.val
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ∀ off ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 off

def path (tag : Val) : List Nat :=
  [0, 1, 2] ++
  (if tag = 24 then [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] else
    [13, 14] ++ (if tag = 4 then [15, 16, 17, 18] else
      [19, 20] ++ (if tag = 21 then [21, 22, 23, 24] else
        [25, 26] ++ (if tag = 6 then [33] else
          [27, 28] ++ (if tag = 3 then [33] else
            [29, 30] ++ (if tag = 8 then [33] else [31, 32])))))) ++
  [34, 35, 36]

abbrev Access := Bool × Val × Nat
abbrev Event := Val × List Access

def eventAt (base state event queue output stack : Val) (site : Nat) : Event :=
  (base + BitVec.ofNat 64 offsets[site]!, match site with
    | 0 => [(false, event + 8, 8)]
    | 3 => [(false, state + 1504, 8)]
    | 5 => [(false, queue, 8)]
    | 7 => [(false, queue + 16, 8)]
    | 10 => [(false, event, 8)]
    | 15 => [(false, event + 24, 8)]
    | 21 => [(false, state + 1336, 8)]
    | 34 => [(true, output, 8)]
    | 36 => [(false, stack, 8)]
    | _ => [])

def observation (s : Cpu) (inst : Instr) : Event :=
  let data := match inst.op with
    | .bin .cmp size dst src =>
      YamuxHeader.X86_64.operandAccess false size s (s.rip + BitVec.ofNat 64 inst.len) dst ++
        YamuxHeader.X86_64.operandAccess false size s (s.rip + BitVec.ofNat 64 inst.len) src
    | .bin .sub size dst src =>
      YamuxHeader.X86_64.operandAccess true size s (s.rip + BitVec.ofNat 64 inst.len) dst ++
        YamuxHeader.X86_64.operandAccess false size s (s.rip + BitVec.ofNat 64 inst.len) src
    | _ => YamuxHeader.X86_64.candidateDataAccess inst s
  (s.rip, data)

def callTrace (base : Val) (s : Cpu) : List Event :=
  (path (kind s)).map (eventAt base s.regs.rdi s.regs.rsi (quicAddress s) s.regs.rdx s.regs.rsp)

inductive Runs (base : Val) : Nat → Cpu → Cpu → Prop
  | refl (s : Cpu) : Runs base 0 s s
  | step {s final : Cpu} {i : Instr} {n : Nat} :
    s.ms = none → fetch base s = some i → Runs base n (step i s) final →
    Runs base (n + 1) s final

inductive ObservedStep (base : Val) : Cpu → Cpu → Event → Prop
  | exec {s : Cpu} (index : Fin (instructions).length) (running : s.ms = none)
      (fetched : fetch base s = some (instructions)[index.val]) :
      ObservedStep base s (step (instructions)[index.val] s) (observation s (instructions)[index.val])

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

end Libp2p.EventRoom.X86_64
