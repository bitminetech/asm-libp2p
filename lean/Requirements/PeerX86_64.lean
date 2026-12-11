import Models.PeerX86_64
import Requirements.SlotX86_64Equal
import Reference.Peer
import Proofs.MplexHeader

namespace Libp2p.Peer.X86_64

open X86
open MplexHeader (Disjoint Span)
open VarintLength.X86_64 (applyStateWrites)

variable [placement : Placement]

def frame (s : Cpu) : Val := s.regs.rsp - 88#64

def privateStack (s : Cpu) : Val := s.regs.rsp - 96#64

def descriptor (s : Cpu) : Val := frame s + 32#64

structure Entry (base : Val) (s : Cpu) (extent : Nat) (g : Geometry) : Prop where
  valid : Valid extent g
  wrapper : HasImage base s.mem
  callee : Slot.X86_64.ImageLoaded (leaf base) s.mem
  running : s.ms = none
  entryPC : s.rip = base
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stateAligned : s.regs.rdi.toNat % 8 = 0
  inputAligned : s.regs.rsi.toNat % 8 = 0
  outputAligned : s.regs.rdx.toNat % 8 = 0
  stateExtent : s.regs.rdi.toNat + extent ≤ 2^64
  inputExtent : s.regs.rsi.toNat + 8 ≤ 2^64
  outputExtent : s.regs.rdx.toNat + 8 ≤ 2^64
  frameExtent : 96 ≤ s.regs.rsp.toNat ∧ s.regs.rsp.toNat + 8 ≤ 2^64
  stateReadable : ∀ i : Fin extent, canonical (s.regs.rdi + BitVec.ofNat 64 i.val) = true
  inputReadable : ∀ i : Fin 8, canonical (s.regs.rsi + BitVec.ofNat 64 i.val) = true
  outputWritable : ∀ i : Fin 8, canonical (s.regs.rdx + BitVec.ofNat 64 i.val) = true
  frameAccessible : ∀ i : Fin 104, canonical (privateStack s + BitVec.ofNat 64 i.val) = true
  calleePC : canonical (leaf base) = true
  joinPC : canonical (base + 93#64) = true
  resumePC : canonical (base + 65#64) = true
  returnPC : canonical (s.mem.readSize .q s.regs.rsp) = true
  startWord : s.mem.readSize .q (s.regs.rdi + 1328#64) = BitVec.ofNat 64 g.start
  countWord : s.mem.readSize .q (s.regs.rdi + 1336#64) = BitVec.ofNat 64 g.count
  leafSkipCanonical : canonical (leaf base + 44#64) = true
  stateFrame : Disjoint s.regs.rdi extent (privateStack s) 104
  inputFrame : Disjoint s.regs.rsi 8 (privateStack s) 104
  outputFrame : Disjoint s.regs.rdx 8 (privateStack s) 104
  inputState : Disjoint s.regs.rsi 8 s.regs.rdi extent
  outputState : Disjoint s.regs.rdx 8 s.regs.rdi extent
  outputInput : Disjoint s.regs.rdx 8 s.regs.rsi 8
  wrapperFrame : Disjoint base image.length (privateStack s) 104
  calleeFrame : Disjoint (leaf base) Slot.X86_64.image.length (privateStack s) 104
  outputWrapper : Disjoint s.regs.rdx 8 base image.length
  outputCallee : Disjoint s.regs.rdx 8 (leaf base) Slot.X86_64.image.length
  codeSeparate : Disjoint base image.length (leaf base) Slot.X86_64.image.length
  returnOutside : ¬ Span base image.length (s.mem.readSize .q s.regs.rsp) ∧
    ¬ Span (leaf base) Slot.X86_64.image.length (s.mem.readSize .q s.regs.rsp)

def observation (s : Cpu) (inst : Instr) : Slot.X86_64.Event :=
  match inst.op with
  | .call (.rel _) => (s.rip, [(true, s.regs.rsp - 8#64, 8)])
  | .bin .cmp .d dst _ => (s.rip, YamuxHeader.X86_64.operandAccess false .d s (s.rip + 4#64) dst)
  | _ => Slot.X86_64.observation s inst

inductive WrapperStep (base : Val) : Cpu → Cpu → Slot.X86_64.Event → Prop
  | exec {s : Cpu} (i : Fin 25)
      (running : s.ms = none)
      (pc : s.rip = base + BitVec.ofNat 64 offsets[i.val]!)
      (fetched : fetch base s = some instructions[i.val]!) :
      WrapperStep base s (X86.step instructions[i.val]! s)
        (observation s instructions[i.val]!)

inductive Step (base : Val) : Cpu → Cpu → Slot.X86_64.Event → Prop
  | caller : WrapperStep base s t event → Step base s t event
  | callee : Span (leaf base) Slot.X86_64.image.length event.1 →
      Slot.X86_64.ObservedStep (leaf base) s t event → Step base s t event

inductive Retires (base : Val) : List Slot.X86_64.Event → Cpu → Cpu → Prop
  | done (s : Cpu) : Retires base [] s s
  | next : Step base s t event → Retires base trace t u → Retires base (event :: trace) s u

def afterSetup (s : Cpu) : Cpu :=
  (List.range 12).foldl (fun a i => step instructions[i]! a) s

def setupTrace (base : Val) (s : Cpu) : List Slot.X86_64.Event :=
  (List.range 12).map fun i =>
    (base + BitVec.ofNat 64 offsets[i]!, match i with
      | 1 => [(true, frame s + 56#64, 8)]
      | 2 => [(true, frame s + 64#64, 8)]
      | 4 => [(false, s.regs.rdi + 1328#64, 8)]
      | 5 => [(true, descriptor s, 8)]
      | 6 => [(false, s.regs.rdi + 1336#64, 8)]
      | 7 => [(true, descriptor s + 8#64, 8)]
      | 8 => [(true, descriptor s + 16#64, 8)]
      | 11 => [(true, privateStack s, 8)]
      | _ => [])

abbrev StackWord := Fin 8

def offset (i : StackWord) : Nat := [40, 48, 56, 0, 96, 64, 72, 80][i.val]!

def slot (s : Cpu) (i : StackWord) : Val := privateStack s + BitVec.ofNat 64 (offset i)

def saved (base : Val) (s : Cpu) (i : StackWord) : Val :=
  match i.val with
  | 0 => s.mem.readSize .q (s.regs.rdi + 1328#64)
  | 1 => s.mem.readSize .q (s.regs.rdi + 1336#64)
  | 2 => 184#64
  | 3 => base + 65#64
  | 4 => s.mem.readSize .q s.regs.rsp
  | 5 => s.regs.rdi
  | 6 => s.regs.rdx
  | _ => 0

def spillSlot (base : Val) (s : Cpu) (m : Mem) (i : StackWord) : Mem :=
  m.writeSize .q (slot s i) (saved base s i)

def spent (base : Val) (s : Cpu) : Mem :=
  ([5, 6, 0, 1, 2, 3] : List StackWord).foldl (spillSlot base s) s.mem

def result (s : Cpu) (g : Geometry) : Val :=
  BitVec.ofNat 64 (lookup g (fun off => s.mem.readSize .q (s.regs.rdi + BitVec.ofNat 64 off))
    (s.mem.readSize .q s.regs.rsi))

def rawResult (s : Cpu) (g : Geometry) : Val :=
  BitVec.ofNat 64 (Slot.lookup (slotTable g)
    (fun off => s.mem.readSize .q (s.regs.rdi + BitVec.ofNat 64 off))
    (s.mem.readSize .q s.regs.rsi))

def resultAddr (s : Cpu) (g : Geometry) : Val := s.regs.rdi + rawResult s g + 4

def leafMemory (base : Val) (s : Cpu) (g : Geometry) : Mem :=
  (spent base s).writeSize .q (slot s 7) (rawResult s g)

def returnMemory (base : Val) (s : Cpu) (g : Geometry) : Mem :=
  (leafMemory base s g).writeSize .q s.regs.rdx (result s g)

def leafTrace (base : Val) (s : Cpu) (g : Geometry) : List Slot.X86_64.Event :=
  Slot.X86_64.trace (leaf base)
    { s with regs := { s.regs with
        rsi := descriptor s
        rdx := s.regs.rsi
        rcx := slot s 7
        rsp := privateStack s } } (slotTable g)

def returnTrace (base : Val) (s : Cpu) (g : Geometry) : List Slot.X86_64.Event :=
  [(base + 65, [(false, slot s 7, 8)]), (base + 70, []), (base + 73, [])] ++
  (if rawResult s g = 0 then [] else
    [(base + 75, [(false, slot s 5, 8)]), (base + 80, []), (base + 83, []),
     (base + 85, [(false, resultAddr s g, 4)]), (base + 89, [])]) ++
  [(base + 93, [(false, slot s 6, 8)]), (base + 98, [(true, s.regs.rdx, 8)]),
   (base + 101, []), (base + 103, []), (base + 107, [(false, s.regs.rsp, 8)])]

def trace (base : Val) (s : Cpu) (g : Geometry) : List Slot.X86_64.Event :=
  (setupTrace base s ++ leafTrace base s g) ++ returnTrace base s g

def PeerSafe (event : Slot.X86_64.Event) (a : Val) : Prop :=
  ∀ write address n, (write, address, n) ∈ event.2 → ∀ j < n, address + BitVec.ofNat 64 j ≠ a

def CodeSafe (base a : Val) : Prop :=
  ¬ Span base image.length a ∧ ¬ Span (leaf base) Slot.X86_64.image.length a

/-- Each peer batch executes before its associated fetched CPU instruction. -/
inductive Interleaves (base : Val) : Cpu → List Slot.X86_64.Event → List (List (Val × BitVec 8)) → Cpu → Prop where
  | done (s : Cpu) (last : List (Val × BitVec 8)) :
      Interleaves base s [] [last] (applyStateWrites s last)
  | cpu {s after final : Cpu} {event : Slot.X86_64.Event} {rest : List Slot.X86_64.Event}
      {before : List (Val × BitVec 8)} {slots : List (List (Val × BitVec 8))} :
      Step base (applyStateWrites s before) after event →
      Interleaves base after rest slots final →
      Interleaves base s (event :: rest) (before :: slots) final

end Libp2p.Peer.X86_64
