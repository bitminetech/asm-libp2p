import Models.NoiseOutARM64
import Models.VarintLengthARM64
import Reference.NoiseOut

namespace Libp2p.NoiseOut.ARM64

open Arm64

abbrev Word := BitVec 64

def used (s : State) : Word := s.mem.read64 (s.readReg64 .x0 + 152)
def wanted (s : State) : Word := s.mem.read64 (s.readReg64 .x1)
def raw (s : State) : Word := s.mem.read64 (s.readReg64 .x0 + 1624)
def flags (s : State) : Word := s.mem.read64 (s.readReg64 .x0 + 8)
def transport (s : State) : Bool := (flags s &&& 64) != 0
def lengths (s : State) : Lengths := ⟨(used s).toNat, (raw s).toNat⟩

def fits (s : State) : Bool := decide ((wanted s).toNat ≤ capacity - (used s).toNat)

def result (s : State) : Reservation := reserve (lengths s) (transport s) (wanted s).toNat

def expectedStatus (s : State) : Word :=
  match result s with
  | .full => 1
  | .reserved .. => 0

def expectedMemory (s : State) : Memory :=
  match result s with
  | .full => s.mem
  | .reserved offset next =>
    let m := s.mem.write64 (s.readReg64 .x0 + 152) (BitVec.ofNat 64 next.used)
    let m := if transport s then m else m.write64 (s.readReg64 .x0 + 1624) (BitVec.ofNat 64 next.raw)
    m.write64 (s.readReg64 .x2) (BitVec.ofNat 64 offset)

abbrev span (p : Word) (n : Nat) (address : Word) : Prop :=
  ∃ i : Fin n, address = p + BitVec.ofNat 64 i.val

def separate (p : Word) (n : Nat) (q : Word) (m : Nat) : Prop :=
  ∀ a, span p n a → ¬ span q m a

structure Entry (base : Word) (s : State) : Prop where
  loaded : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base
  valid : Valid (lengths s)
  codeExtent : base.toNat + 68 ≤ 2 ^ 64
  connExtent : (s.readReg64 .x0).toNat + connectionExtent ≤ 2 ^ 64
  inputExtent : (s.readReg64 .x1).toNat + 8 ≤ 2 ^ 64
  outputExtent : (s.readReg64 .x2).toNat + 8 ≤ 2 ^ 64
  connAligned : (s.readReg64 .x0).toNat % 8 = 0
  inputAligned : (s.readReg64 .x1).toNat % 8 = 0
  outputAligned : (s.readReg64 .x2).toNat % 8 = 0
  usedReadable : s.mem.canRead (s.readReg64 .x0 + 152) 8 = true
  inputReadable : s.mem.canRead (s.readReg64 .x1) 8 = true
  flagsReadable : s.mem.canRead (s.readReg64 .x0 + 8) 8 = true
  usedWritable : s.mem.canWrite (s.readReg64 .x0 + 152) 8 = true
  rawReadable : s.mem.canRead (s.readReg64 .x0 + 1624) 8 = true
  rawWritable : s.mem.canWrite (s.readReg64 .x0 + 1624) 8 = true
  outputWritable : s.mem.canWrite (s.readReg64 .x2) 8 = true
  connInput : separate (s.readReg64 .x0) connectionExtent (s.readReg64 .x1) 8
  connOutput : separate (s.readReg64 .x0) connectionExtent (s.readReg64 .x2) 8
  inputOutput : separate (s.readReg64 .x1) 8 (s.readReg64 .x2) 8
  codeConn : separate base 68 (s.readReg64 .x0) connectionExtent
  codeOutput : separate base 68 (s.readReg64 .x2) 8
  returnConn : separate (s.readReg64 .lr) 4 (s.readReg64 .x0) connectionExtent
  returnOutput : separate (s.readReg64 .lr) 4 (s.readReg64 .x2) 8
  stackAligned : s.sp.toNat % 16 = 0
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnOutside : ∀ i : Fin 17, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)

abbrev Access := Word × Option (Bool × Word × Nat)

def observe (s : State) (i : Instr) : Access :=
  (s.pc, match i with
    | .ldr _ width _ _ mode => some (false, (evalAddrMode s mode).1, width.bytes)
    | .str width _ mode => some (true, (evalAddrMode s mode).1, width.bytes)
    | _ => none)

def grant (s : State) (i : Instr) : Prop :=
  match i with
  | .ldr _ width _ _ mode => s.mem.canRead (evalAddrMode s mode).1 width.bytes = true
  | .str width _ mode => s.mem.canWrite (evalAddrMode s mode).1 width.bytes = true
  | _ => True

def eventAt (base : Word) (s : State) (site : Nat) : Access :=
  (base + BitVec.ofNat 64 (4 * site), match site with
    | 0 => some (false, s.readReg64 .x0 + 152, 8)
    | 1 => some (false, s.readReg64 .x1, 8)
    | 7 => some (true, s.readReg64 .x0 + 152, 8)
    | 8 => some (false, s.readReg64 .x0 + 8, 8)
    | 11 => some (true, s.readReg64 .x0 + 1624, 8)
    | 12 => some (true, s.readReg64 .x2, 8)
    | _ => none)

def path (s : State) : List Nat :=
  [0, 1, 2, 3, 4, 5] ++
    if fits s then [6, 7, 8, 9, 10] ++ (if transport s then [] else [11]) ++ [12, 13, 14]
    else [15, 16]

def callTrace (base : Word) (s : State) : List Access :=
  (path s).map (eventAt base s)

inductive ObservedStep (p : Program) : State → State → Access → Prop
  | exec {s : State} {i : Instr} (running : s.status = .Running)
      (fetched : p.fetchMem s.mem s.pc = some i) (leaf : i ∈ instructions)
      (access : grant s i) : ObservedStep p s (p.evalInst i s) (observe s i)

inductive Retires (p : Program) : List Access → State → State → Prop
  | done (s : State) : Retires p [] s s
  | next {event trace initial after final} : ObservedStep p initial after event →
      Retires p trace after final → Retires p (event :: trace) initial final

def Protected (base : Word) (s : State) (address : Word) : Prop :=
  span base 68 address ∨ span (s.readReg64 .x0) connectionExtent address ∨
    span (s.readReg64 .x1) 8 address ∨ span (s.readReg64 .x2) 8 address ∨
    span (s.readReg64 .lr) 4 address

inductive Interleaves (p : Program) (footprint : Word → Prop) : List Access → State → State → Prop
  | done (s : State) : Interleaves p footprint [] s s
  | cpu {event trace initial after final} : ObservedStep p initial after event →
      Interleaves p footprint trace after final → Interleaves p footprint (event :: trace) initial final
  | peer {trace initial final} (address : Word) (byte : BitVec 8) (apart : ¬ footprint address) :
      Interleaves p footprint trace (Libp2p.VarintLength.ARM64.patchState initial address byte) final →
      Interleaves p footprint trace initial final

end Libp2p.NoiseOut.ARM64
