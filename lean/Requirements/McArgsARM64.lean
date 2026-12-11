import Models.McArgsARM64

namespace Libp2p.McArgs.ARM64

open Arm64

abbrev Address := BitVec 64
abbrev Site := Fin 11

def atSite (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 (4 * i.val)
def indexAddress (s : State) : Address := s.readReg64 .x0 + 1408
def countAddress (s : State) : Address := s.readReg64 .x0 + 1400
def entriesAddress (s : State) : Address := s.readReg64 .x0 + 1392
def strideAddress (s : State) : Address := s.readReg64 .x0 + 1416
def stateBytes (s : State) : Nat := (s.mem.read64 (s.readReg64 .x0)).toNat

def output (s : State) (i : Fin 4) : Address :=
  s.readReg64 (.gpr (BitVec.ofNat 5 (i.val + 1)))

def description (s : State) : Description :=
  describe (s.mem.read64 (entriesAddress s)).toNat (s.mem.read64 (countAddress s)).toNat
    (s.mem.read64 (indexAddress s)).toNat (s.mem.read64 (strideAddress s)).toNat

def resultWord (s : State) (i : Fin 4) : Address :=
  let d := description s
  BitVec.ofNat 64 (match i.val with
    | 0 => d.indexOffset
    | 1 => d.slots
    | 2 => d.entriesOffset
    | _ => d.stride)

def storeOutput (s : State) (m : Memory) (i : Fin 4) : Memory :=
  m.write64 (output s i) (resultWord s i)

def resultMemory (s : State) : Memory :=
  storeOutput s (storeOutput s (storeOutput s (storeOutput s s.mem 0) 1) 2) 3

def Span (base : Address) (n : Nat) (a : Address) : Prop :=
  ∃ i < n, a = base + BitVec.ofNat 64 i

def OutputByte (s : State) (a : Address) : Prop :=
  ∃ i : Fin 4, Span (output s i) 8 a

structure Entry (base : Address) (s : State) : Prop where
  loaded : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base
  layout : Layout (stateBytes s) (s.mem.read64 (entriesAddress s)).toNat
    (s.mem.read64 (countAddress s)).toNat (s.mem.read64 (indexAddress s)).toNat (s.mem.read64 (strideAddress s)).toNat
  stateSpan : (s.readReg64 .x0).toNat + stateBytes s ≤ 2^64
  outputSpan : ∀ i, (output s i).toNat + 8 ≤ 2^64
  indexReadable : s.mem.canRead (indexAddress s) 8 = true
  countReadable : s.mem.canRead (countAddress s) 8 = true
  entriesReadable : s.mem.canRead (entriesAddress s) 8 = true
  strideReadable : s.mem.canRead (strideAddress s) 8 = true
  outputWritable : ∀ i, s.mem.canWrite (output s i) 8 = true
  aligned : ∀ r ∈ [.x0, .x1, x2, x3, x4], (s.readReg64 r).toNat % 8 = 0
  separate : ∀ a, OutputByte s a → ¬(Span (s.readReg64 .x0) (stateBytes s) a ∨ Span base 44 a)
  outputsApart : ∀ i j : Fin 4, i ≠ j → ∀ a, Span (output s i) 8 a → ¬Span (output s j) 8 a
  returnOutside : ∀ i : Site, s.readReg64 .lr ≠ atSite base i
  stackAligned : s.sp.toNat % 16 = 0

structure DataAccess where
  address : Address
  size : Nat
  writes : Bool

abbrev Access := Address × Option DataAccess

def observe (s : State) (inst : Instr) : Access :=
  (s.pc, match inst with
    | .ldr _ width _ _ mode => some ⟨(evalAddrMode s mode).1, width.bytes, false⟩
    | .str width _ mode => some ⟨(evalAddrMode s mode).1, width.bytes, true⟩
    | _ => none)

def granted (s : State) : Instr → Prop
  | .ldr _ width _ _ mode => s.mem.canRead (evalAddrMode s mode).1 width.bytes = true
  | .str width _ mode => s.mem.canWrite (evalAddrMode s mode).1 width.bytes = true
  | _ => True

def eventAt (base : Address) (s : State) (i : Site) : Access :=
  (atSite base i, match i.val with
    | 0 => some ⟨indexAddress s, 8, false⟩
    | 1 => some ⟨output s 0, 8, true⟩
    | 2 => some ⟨countAddress s, 8, false⟩
    | 4 => some ⟨output s 1, 8, true⟩
    | 5 => some ⟨entriesAddress s, 8, false⟩
    | 6 => some ⟨output s 2, 8, true⟩
    | 7 => some ⟨strideAddress s, 8, false⟩
    | 8 => some ⟨output s 3, 8, true⟩
    | _ => none)

def callTrace (base : Address) (s : State) : List Access :=
  (List.finRange 11).map (eventAt base s)

inductive FetchedTrace (base : Address) : List Access → State → State → Prop where
  | done (s : State) : FetchedTrace base [] s s
  | step {site : Site} {s t u : State} {trace : List Access}
      (loaded : (program base).fetchMem s.mem s.pc = some instructions[site.val]!)
      (running : s.status = .Running)
      (allowed : granted s instructions[site.val]!)
      (effect : (program base).evalInst instructions[site.val]! s = t)
      (tail : FetchedTrace base trace t u) :
      FetchedTrace base (observe s instructions[site.val]! :: trace) s u

abbrev PeerWrite := Address × BitVec 8

def patchState (s : State) (p : Address) (v : BitVec 8) : State :=
  s.setMem (s.mem.write8 p v)

def applyWrites (s : State) (writes : List PeerWrite) : State :=
  writes.foldl (fun t w => patchState t w.1 w.2) s

def CodeApart (a : Address) (trace : List Access) : Prop :=
  ∀ event ∈ trace, ∀ i : Fin 4, event.1 + BitVec.ofNat 64 i.val ≠ a

def DataApart (a : Address) (trace : List Access) : Prop :=
  ∀ event ∈ trace, ∀ access, event.2 = some access →
    ∀ i : Fin access.size, access.address + BitVec.ofNat 64 i.val ≠ a

inductive Interleaves (base : Address) : List Access → State → State → Prop where
  | done (s : State) : Interleaves base [] s s
  | cpu {s t u event rest} : FetchedTrace base [event] s t →
      Interleaves base rest t u → Interleaves base (event :: rest) s u
  | peer {s t trace} (address : Address) (byte : BitVec 8)
      (code : CodeApart address trace) (data : DataApart address trace)
      (tail : Interleaves base trace (patchState s address byte) t) :
      Interleaves base trace s t

end Libp2p.McArgs.ARM64
