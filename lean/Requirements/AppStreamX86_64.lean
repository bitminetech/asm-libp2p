import Models.AppStreamX86_64
import Requirements.StreamX86_64Equal
import Reference.AppStream

namespace Libp2p.AppStream.X86_64

open X86
open MplexHeader (Span Disjoint)
open VarintLength.X86_64 (applyStateWrites)

variable [placement : Placement] [streamPlacement : Stream.X86_64.Placement]

abbrev Geometry := Stream.Geometry
abbrev Access := Slot.X86_64.Event
/-- CMP and TEST also read a memory operand in destination position. -/
def observation (s : Cpu) (i : Instr) : Access :=
  match i.op with
  | .bin .cmp size dst src | .bin .test size dst src =>
    let next := s.rip + BitVec.ofNat 64 i.len
    (s.rip, YamuxHeader.X86_64.operandAccess false size s next dst ++
      YamuxHeader.X86_64.operandAccess false size s next src)
  | _ => Stream.X86_64.observation s i
abbrev PeerSafe := Stream.X86_64.PeerSafe

def frame (s : Cpu) : Val := s.regs.rsp - 56

def wholeFrame (s : Cpu) : Val := s.regs.rsp - 128

def resultSlot (s : Cpu) : Val := frame s + 48

def slotCode (base : Val) : Val := Stream.X86_64.leaf (leaf base)

structure Entry (base : Val) (s : Cpu) (extent : Nat) (g : Geometry) : Prop where
  valid : Stream.Valid extent g
  wrapper : HasImage base s.mem
  streamImage : Stream.X86_64.HasImage (leaf base) s.mem
  slotImage : Slot.X86_64.ImageLoaded (slotCode base) s.mem
  running : s.ms = none
  entryPC : s.rip = base
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stateAligned : s.regs.rdi.toNat % 8 = 0
  inputAligned : s.regs.rsi.toNat % 8 = 0
  outputAligned : s.regs.rdx.toNat % 8 = 0
  stateExtent : s.regs.rdi.toNat + extent ≤ 2^64
  inputExtent : s.regs.rsi.toNat + 8 ≤ 2^64
  outputExtent : s.regs.rdx.toNat + 8 ≤ 2^64
  frameExtent : 128 ≤ s.regs.rsp.toNat ∧ s.regs.rsp.toNat + 8 ≤ 2^64
  stateReadable : ∀ i : Fin extent, canonical (s.regs.rdi + BitVec.ofNat 64 i.val) = true
  inputReadable : ∀ i : Fin 8, canonical (s.regs.rsi + BitVec.ofNat 64 i.val) = true
  outputWritable : ∀ i : Fin 8, canonical (s.regs.rdx + BitVec.ofNat 64 i.val) = true
  frameAccessible : ∀ i : Fin 136, canonical (wholeFrame s + BitVec.ofNat 64 i.val) = true
  codeCanonical : ∀ i : Fin 75, canonical (base + BitVec.ofNat 64 i.val) = true
  streamPC : canonical (leaf base) = true
  streamResumePC : canonical (leaf base + 53#64) = true
  slotPC : canonical (slotCode base) = true
  slotSkipPC : canonical (slotCode base + 44#64) = true
  returnPC : canonical (s.mem.readSize .q s.regs.rsp) = true
  startWord : s.mem.readSize .q (s.regs.rdi + 1312#64) = BitVec.ofNat 64 g.start
  countWord : s.mem.readSize .q (s.regs.rdi + 1320#64) = BitVec.ofNat 64 g.count
  stateFrame : Disjoint s.regs.rdi extent (wholeFrame s) 136
  inputFrame : Disjoint s.regs.rsi 8 (wholeFrame s) 136
  outputFrame : Disjoint s.regs.rdx 8 (wholeFrame s) 136
  inputState : Disjoint s.regs.rsi 8 s.regs.rdi extent
  outputState : Disjoint s.regs.rdx 8 s.regs.rdi extent
  outputInput : Disjoint s.regs.rdx 8 s.regs.rsi 8
  appFrame : Disjoint base image.length (wholeFrame s) 136
  streamFrame : Disjoint (leaf base) Stream.X86_64.image.length (wholeFrame s) 136
  slotFrame : Disjoint (slotCode base) Slot.X86_64.image.length (wholeFrame s) 136
  appStreamApart : Disjoint base image.length (leaf base) Stream.X86_64.image.length
  appSlotApart : Disjoint base image.length (slotCode base) Slot.X86_64.image.length
  streamSlotApart : Disjoint (leaf base) Stream.X86_64.image.length (slotCode base) Slot.X86_64.image.length
  outputApp : Disjoint s.regs.rdx 8 base image.length
  outputStream : Disjoint s.regs.rdx 8 (leaf base) Stream.X86_64.image.length
  outputSlot : Disjoint s.regs.rdx 8 (slotCode base) Slot.X86_64.image.length
  returnOutside : ¬ Span base image.length (s.mem.readSize .q s.regs.rsp) ∧
    ¬ Span (leaf base) Stream.X86_64.image.length (s.mem.readSize .q s.regs.rsp) ∧
    ¬ Span (slotCode base) Slot.X86_64.image.length (s.mem.readSize .q s.regs.rsp)

def site (base : Val) (i : Nat) : Val := base + BitVec.ofNat 64 offsets[i]!

inductive Step (base : Val) : Cpu → Cpu → Access → Prop
  | app {s : Cpu} (i : Fin 19)
      (running : s.ms = none)
      (pc : s.rip = site base i)
      (fetched : fetch base s = some instructions[i.val]!) :
      Step base s (step instructions[i.val]! s) (observation s instructions[i.val]!)
  | stream : Stream.X86_64.Step (leaf base) s t event → Step base s t event

inductive Retires (base : Val) : List Access → Cpu → Cpu → Prop
  | done (s : Cpu) : Retires base [] s s
  | next : Step base s t event → Retires base trace t u → Retires base (event :: trace) s u

def CodeSafe (base a : Val) : Prop :=
  ¬ Span base image.length a ∧ Stream.X86_64.CodeSafe (leaf base) a

abbrev PeerWrite := Val × BitVec 8

inductive Interleaves (base : Val) : Cpu → List Access → List (List PeerWrite) → Cpu → Prop where
  | done (s : Cpu) (last : List PeerWrite) :
      Interleaves base s [] [last] (applyStateWrites s last)
  | cpu {s after final : Cpu} {event : Access} {rest : List Access}
      {before : List PeerWrite} {slots : List (List PeerWrite)} :
      Step base (applyStateWrites s before) after event → Interleaves base after rest slots final →
      Interleaves base s (event :: rest) (before :: slots) final

def wordAt (s : Cpu) (offset : Nat) : Val :=
  s.mem.readSize .q (s.regs.rdi + BitVec.ofNat 64 offset)

def handle (s : Cpu) : Val := s.mem.readSize .q s.regs.rsi
def live (s : Cpu) (g : Geometry) : Nat := Stream.lookup g (wordAt s) (handle s)
def result (s : Cpu) (g : Geometry) : Val := BitVec.ofNat 64 (lookup g (wordAt s) (handle s))

def prefixTrace (base : Val) (s : Cpu) : List Access :=
  [(site base 0, []), (site base 1, [(true, frame s + 32, 8)]),
   (site base 2, [(true, frame s + 40, 8)]), (site base 3, []),
   (site base 4, [(true, frame s - 8, 8)])]

def invoke (s : Cpu) : Cpu :=
  (List.range 5).foldl (fun a i => step instructions[i]! a) s

def suffixPath (s : Cpu) (g : Geometry) : List Nat :=
  let slot := live s g
  [5, 6, 7, 8, 9] ++
    (if slot = 0 then [] else
      [10, 11] ++
        (if wordAt s (slot + kindField) = applicationKind then
          [12, 13] ++ (if reported (wordAt s (slot + flagsField)) then [] else [14])
        else [14])) ++ [15, 16, 17, 18]

def suffixTrace (base : Val) (s : Cpu) (g : Geometry) : List Access :=
  (suffixPath s g).map fun i =>
    (site base i, match i with
      | 5 => [(false, frame s + 32, 8)]
      | 6 => [(false, frame s + 40, 8)]
      | 7 => [(false, resultSlot s, 8)]
      | 10 => [(false, s.regs.rdi + BitVec.ofNat 64 (live s g + kindField), 8)]
      | 12 => [(false, s.regs.rdi + BitVec.ofNat 64 (live s g + flagsField), 8)]
      | 15 => [(true, s.regs.rdx, 8)]
      | 18 => [(false, s.regs.rsp, 8)]
      | _ => [])

def trace (base : Val) (s : Cpu) (g : Geometry) : List Access :=
  prefixTrace base s ++ (Stream.X86_64.trace (leaf base) (invoke s) g ++ suffixTrace base s g)

def finalMemory (base : Val) (s : Cpu) (g : Geometry) : Mem :=
  (Stream.X86_64.returnMemory (leaf base) (invoke s) g).writeSize .q s.regs.rdx (result s g)

end Libp2p.AppStream.X86_64
