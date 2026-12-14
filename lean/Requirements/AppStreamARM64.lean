import Models.AppStreamARM64
import Requirements.StreamARM64Equal
import Reference.AppStream

namespace Libp2p.AppStream.ARM64

open Arm64
open MplexHeader (Span Disjoint)
open Slot.ARM64 (x2)
open VarintLength.ARM64 (applyStateWrites)

variable [placement : Placement] [streamPlacement : Stream.ARM64.Placement]

abbrev Geometry := Stream.Geometry
abbrev Access := Stream.ARM64.Access
abbrev PeerWrite := Stream.ARM64.PeerWrite
abbrev observed := Stream.ARM64.observed
abbrev granted := Stream.ARM64.granted
abbrev PeerSafe := Stream.ARM64.PeerSafe
abbrev node := Stream.ARM64.node
abbrev input := Stream.ARM64.input
abbrev output := Stream.ARM64.output
abbrev frame := Stream.ARM64.frame

def wholeFrame (s : State) : Val := s.sp - 96

def callOutput (s : State) : Val := frame s + 32

def slotCode (base : Val) : Val := Stream.ARM64.leaf (leaf base)

structure Entry (base : Val) (s : State) (extent : Nat) (g : Geometry) : Prop where
  valid : Stream.Valid extent g
  image : HasImage base s.mem
  streamImage : Stream.ARM64.HasImage (leaf base) s.mem
  slotImage : Slot.ARM64.HasImage (slotCode base) s.mem
  running : s.status = .Running
  entryPC : s.pc = base
  alignedStack : s.sp.toNat % 16 = 0
  frameExtent : 96 ≤ s.sp.toNat
  alignedState : (node s).toNat % 8 = 0
  alignedInput : (input s).toNat % 8 = 0
  alignedOutput : (output s).toNat % 8 = 0
  stateExtent : (node s).toNat + extent ≤ 2^64
  inputExtent : (input s).toNat + 8 ≤ 2^64
  outputExtent : (output s).toNat + 8 ≤ 2^64
  stackRead : ∀ i : Fin 12, s.mem.canRead (wholeFrame s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  stackWrite : ∀ i : Fin 12, s.mem.canWrite (wholeFrame s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  stateRead : ∀ i, i + 8 ≤ extent → s.mem.canRead (node s + BitVec.ofNat 64 i) 8 = true
  inputRead : s.mem.canRead (input s) 8 = true
  outputWrite : s.mem.canWrite (output s) 8 = true
  startWord : s.mem.read64 (node s + 1312#64) = BitVec.ofNat 64 g.start
  countWord : s.mem.read64 (node s + 1320#64) = BitVec.ofNat 64 g.count
  stateFrame : Disjoint (node s) extent (wholeFrame s) 96
  inputFrame : Disjoint (input s) 8 (wholeFrame s) 96
  outputFrame : Disjoint (output s) 8 (wholeFrame s) 96
  inputState : Disjoint (input s) 8 (node s) extent
  outputState : Disjoint (output s) 8 (node s) extent
  outputInput : Disjoint (output s) 8 (input s) 8
  appFrame : Disjoint base 76 (wholeFrame s) 96
  streamFrame : Disjoint (leaf base) 52 (wholeFrame s) 96
  slotFrame : Disjoint (slotCode base) 76 (wholeFrame s) 96
  appStreamApart : Disjoint base 76 (leaf base) 52
  appSlotApart : Disjoint base 76 (slotCode base) 76
  streamSlotApart : Disjoint (leaf base) 52 (slotCode base) 76
  outputApp : Disjoint (output s) 8 base 76
  outputStream : Disjoint (output s) 8 (leaf base) 52
  outputSlot : Disjoint (output s) 8 (slotCode base) 76
  returnOutside : ¬ Span base 76 (s.readReg64 .lr) ∧
    ¬ Span (leaf base) 52 (s.readReg64 .lr) ∧ ¬ Span (slotCode base) 76 (s.readReg64 .lr)

inductive Step (base : Val) : State → State → Access → Prop
  | app {s : State} (i : Fin 19)
      (running : s.status = .Running)
      (pc : s.pc = site base i)
      (fetched : (program base).fetchMem s.mem s.pc = some instructions[i.val]!)
      (grant : granted s instructions[i.val]!) :
      Step base s ((program base).evalInst instructions[i.val]! s) (observed s instructions[i.val]!)
  | stream : Stream.ARM64.Step (leaf base) s t event → Step base s t event

inductive Retires (base : Val) : List Access → State → State → Prop
  | done (s : State) : Retires base [] s s
  | next : Step base s t event → Retires base trace t u → Retires base (event :: trace) s u

inductive Interleaves (base : Val) : State → List Access → List (List PeerWrite) → State → Prop
  | done (s : State) (tail : List PeerWrite) : Interleaves base s [] [tail] (applyStateWrites s tail)
  | cpu {s after final : State} {e : Access} {trace : List Access}
      {batch : List PeerWrite} {slots : List (List PeerWrite)} :
      Step base (applyStateWrites s batch) after e → Interleaves base after trace slots final →
      Interleaves base s (e :: trace) (batch :: slots) final

def wordAt (s : State) (offset : Nat) : Val := s.mem.read64 (node s + BitVec.ofNat 64 offset)
def handle (s : State) : Val := s.mem.read64 (input s)
def live (s : State) (g : Geometry) : Nat := Stream.lookup g (wordAt s) (handle s)
def result (s : State) (g : Geometry) : Val :=
  BitVec.ofNat 64 (lookup g (wordAt s) (handle s))

def prefixMemory (s : State) : Memory :=
  let frameRecord := (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s + 8) (s.readReg64 .lr)
  let stateSaved := frameRecord.write64 (frame s + 16) (node s)
  stateSaved.write64 (frame s + 24) (output s)

def invoke (base : Val) (s : State) : State :=
  { s with
    sp := frame s
    pc := leaf base
    mem := prefixMemory s
    regs := ((s.regs.write 29#5 (frame s)).write 2#5 (callOutput s)).write 30#5 (site base 5) }

def prefixTrace (base : Val) (s : State) : List Access :=
  [(site base 0, [(frame s, 8, true), (frame s + 8, 8, true)]), (site base 1, []),
   (site base 2, [(frame s + 16, 8, true), (frame s + 24, 8, true)]),
   (site base 3, []), (site base 4, [])]

def suffixPath (s : State) (g : Geometry) : List Nat :=
  let slot := live s g
  [5, 6, 7] ++
    (if slot = 0 then [] else
      [8, 9, 10, 11] ++
        (if wordAt s (slot + kindField) = applicationKind then
          [12, 13] ++ (if reported (wordAt s (slot + flagsField)) then [] else [14])
        else [14])) ++ [15, 16, 17, 18]

def suffixTrace (base : Val) (s : State) (g : Geometry) : List Access :=
  (suffixPath s g).map fun i =>
    (site base i, match i with
      | 5 => [(frame s + 16, 8, false), (frame s + 24, 8, false)]
      | 6 => [(callOutput s, 8, false)]
      | 9 => [(node s + BitVec.ofNat 64 (live s g + kindField), 8, false)]
      | 12 => [(node s + BitVec.ofNat 64 (live s g + flagsField), 8, false)]
      | 15 => [(output s, 8, true)]
      | 17 => [(frame s, 8, false), (frame s + 8, 8, false)]
      | _ => [])

def fullTrace (base : Val) (s : State) (g : Geometry) : List Access :=
  prefixTrace base s ++ (Stream.ARM64.fullTrace (leaf base) (invoke base s) g ++ suffixTrace base s g)

def finalMemory (base : Val) (s : State) (g : Geometry) : Memory :=
  (Stream.ARM64.finalMemory (invoke base s) g).write64 (output s) (result s g)

def AuthorizedAccess (s : State) (extent : Nat) (p : Val) (n : Nat) (w : Bool) : Prop :=
  n = 8 ∧ (∃ i : Fin 12, p = wholeFrame s + BitVec.ofNat 64 (8 * i.val)) ∨
  n = 8 ∧ (if w then p = output s else
    p = input s ∨ ∃ offset, offset + 8 ≤ extent ∧ offset % 8 = 0 ∧
      p = node s + BitVec.ofNat 64 offset)

end Libp2p.AppStream.ARM64
