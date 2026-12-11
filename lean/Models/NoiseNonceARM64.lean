import Models.NoiseNonce
import Models.VarintLengthARM64
import Arm64.Trusted.ISA.Semantics

namespace Libp2p.NoiseNonce.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400002, 0xd3607c43, 0xf9000023, 0xd360fc42, 0xf9000422, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x2 (.Offset .x0 0),
   .bitfield .W64 .UBFM .x3 .x2 32 31,
   .str .X64 .x3 (.Offset .x1 0),
   .bitfield .W64 .UBFM .x2 .x2 32 63,
   .str .X64 .x2 (.Offset .x1 8),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr]

def program (base : BitVec 64) : Program := Program.ofWords base words

def offset (i : Fin 7) : BitVec 64 := BitVec.ofNat 64 (4 * i.val)

def ImageLoaded (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ i : Fin 7, let pc := base + offset i
    pc.toNat % 4 = 0 ∧ memory.canExec pc 4 = true ∧ memory.read32 pc = words[i.val]!

inductive Access where
  | read64 (address : BitVec 64)
  | write64 (address : BitVec 64)
  deriving DecidableEq

abbrev Event := BitVec 64 × Option Access

def observe (s : State) (i : Instr) : Event :=
  (s.pc, match i with
    | .ldr _ _ _ _ mode => some (.read64 (evalAddrMode s mode).1)
    | .str _ _ mode => some (.write64 (evalAddrMode s mode).1)
    | _ => none)

def accessGranted (s : State) (i : Instr) : Prop :=
  match observe s i |>.2 with
  | some (.read64 p) => s.mem.canRead p 8 = true
  | some (.write64 p) => s.mem.canWrite p 8 = true
  | none => True

inductive Retires (p : Program) : State → List Event → State → Prop
  | done (s : State) : Retires p s [] s
  | next {s final : State} {i : Instr} {trace : List Event}
      (running : s.status = .Running) (fetched : p.fetchMem s.mem s.pc = some i)
      (leaf : i ∈ instructions) (grant : accessGranted s i)
      (tail : Retires p (p.evalInst i s) trace final) :
      Retires p s (observe s i :: trace) final

def trace (base input output : BitVec 64) : List Event :=
  [(base, some (.read64 input)), (base + 4, none),
   (base + 8, some (.write64 output)), (base + 12, none),
   (base + 16, some (.write64 (output + 8))), (base + 20, none),
   (base + 24, none)]

theorem image_decode : words.map decode = instructions.map some := by
  decide +kernel

def CodeSeparate (base output : BitVec 64) : Prop :=
  ∀ (i : Fin 7) (j : Fin 4) (k : Fin 16),
    base + offset i + BitVec.ofNat 64 j.val ≠ output + BitVec.ofNat 64 k.val

def counter (s : State) : BitVec 64 := s.mem.read64 (s.readReg64 .x0)

def writeOutput (s : State) : Memory :=
  let p := s.readReg64 .x1
  (s.mem.write64 p (lowWord (counter s))).write64 (p + 8) (highWord (counter s))

def ambient (s : State) : State :=
  { s with regs := RegFile.empty, pc := 0, mem := Memory.empty }

abbrev patch := Libp2p.VarintLength.ARM64.patchState
abbrev applyWrites := Libp2p.VarintLength.ARM64.applyStateWrites

def Access.address : Access → BitVec 64
  | .read64 p | .write64 p => p

def CodeApart (a : BitVec 64) (event : Event) : Prop :=
  ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ a

def DataApart (a : BitVec 64) (event : Event) : Prop :=
  ∀ op, event.2 = some op → ∀ k : Fin 8, op.address + BitVec.ofNat 64 k.val ≠ a

inductive Interleaves (p : Program) : State → List Event → State → Prop
  | done (s : State) : Interleaves p s [] s
  | cpu {s final : State} {i : Instr} {trace : List Event}
      (running : s.status = .Running) (fetched : p.fetchMem s.mem s.pc = some i)
      (leaf : i ∈ instructions) (grant : accessGranted s i)
      (tail : Interleaves p (p.evalInst i s) trace final) :
      Interleaves p s (observe s i :: trace) final
  | peer {s final : State} {trace : List Event} (a : BitVec 64) (b : BitVec 8)
      (code : ∀ event ∈ trace, CodeApart a event)
      (data : ∀ event ∈ trace, DataApart a event)
      (tail : Interleaves p (patch s a b) trace final) :
      Interleaves p s trace final

end Libp2p.NoiseNonce.ARM64
