import Arm64.Trusted.ISA.Semantics

namespace Libp2p.VarintLength.ARM64

open Arm64

/-- ARM64 words from the local leaf. Artifact correspondence is a separate obligation. -/
def words : List (BitVec 32) :=
  [0xf9400002, 0xd2800023, 0xf102005f, 0x54000083, 0xd347fc42,
   0x91000463, 0x17fffffc, 0xf9000023, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 0) 0),
   .moveWide .W64 .MOVZ (.gpr 3) 1 0,
   .addSubImm .W64 .SUBS .xzr (.gpr 2) 128 false,
   .bCond .CC 16,
   .bitfield .W64 .UBFM (.gpr 2) (.gpr 2) 7 63,
   .addSubImm .W64 .ADD (.gpr 3) (.gpr 3) 1 false,
   .b 0xfffffffffffffff0,
   .str .X64 (.gpr 3) (.Offset (.gpr 1) 0),
   .moveWide .W64 .MOVZ (.gpr 0) 0 0,
   .ret (.gpr 30)]

def program (base : BitVec 64) : Program := Program.ofWords base words

/-- The linked image is executable and readable at each instruction address. -/
def ImageLoaded (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ index : Fin 10,
    let pc := base + BitVec.ofNat 64 (4 * index.val)
    pc.toNat % 4 = 0 ∧ memory.canExec pc 4 = true ∧ memory.read32 pc = words[index.val]!

/-- Exact-length version of the pinned model's reflexive-transitive step relation. -/
inductive StepsN (p : Program) : Nat → State → State → Prop
  | refl (state) : StepsN p 0 state state
  | step {n a b c} : Step p a b → StepsN p n b c → StepsN p (n + 1) a c

/-- Everything other than the documented scalar, flags, PC and memory frame. -/
def ambient (s : State) : State :=
  { s with regs := RegFile.empty, pc := 0, pstate := PState.zero, mem := Memory.empty }

/-- One byte of permitted peer progress in the shared memory. -/
def patchState (s : State) (a : BitVec 64) (b : BitVec 8) : State :=
  s.setMem (s.mem.write8 a b)

/-- Execute peer stores in chronological order. -/
def applyStateWrites (s : State) (writes : List (BitVec 64 × BitVec 8)) : State :=
  writes.foldl (fun state write => patchState state write.1 write.2) s

/-- A fetched instruction address and any data address it accesses. Both data
instructions in this leaf access eight bytes at the reported address. -/
abbrev Access := BitVec 64 × Option (BitVec 64)

def observe (s : State) (i : Instr) : Access :=
  (s.pc, match i with
    | .ldr _ _ _ _ mode => some (evalAddrMode s mode).1
    | .str _ _ mode => some (evalAddrMode s mode).1
    | _ => none)

def accessGranted (s : State) (inst : Instr) : Prop :=
  match inst with
  | .ldr _ _ _ _ mode => s.mem.canRead (evalAddrMode s mode).1 8 = true
  | .str _ _ mode => s.mem.canWrite (evalAddrMode s mode).1 8 = true
  | _ => True

inductive ObservedStep (p : Program) : State → State → Access → Prop
  | exec {s : State} {i : Instr} (running : s.status = .Running)
      (fetched : p.fetchMem s.mem s.pc = some i) (leaf : i ∈ instructions) (grant : accessGranted s i) :
      ObservedStep p s (p.evalInst i s) (observe s i)

inductive Retires (p : Program) : List Access → State → State → Prop
  | done (s : State) : Retires p [] s s
  | next {event trace initial after final} : ObservedStep p initial after event →
      Retires p trace after final → Retires p (event :: trace) initial final

/-- A schedule may place a permitted peer byte store between any two
retired instructions. Peer writes must avoid all remaining fetched code and
data accesses; concurrent readers do not change the state. -/
inductive Interleaves (p : Program) : List Access → State → State → Prop
  | done (s : State) : Interleaves p [] s s
  | cpu {event trace initial after final} : ObservedStep p initial after event →
      Interleaves p trace after final → Interleaves p (event :: trace) initial final
  | peer {trace initial final} (a : BitVec 64) (b : BitVec 8)
      (code : ∀ event ∈ trace, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ a)
      (data : ∀ event ∈ trace, ∀ p, event.2 = some p → ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ a) :
      Interleaves p trace (patchState initial a b) final → Interleaves p trace initial final

def iterationTrace (base : BitVec 64) : List Access :=
  [(base + 8, none), (base + 12, none), (base + 16, none),
   (base + 20, none), (base + 24, none)]

def finishTrace (base output : BitVec 64) : List Access :=
  [(base + 8, none), (base + 12, none), (base + 28, some output),
   (base + 32, none), (base + 36, none)]

def callTrace (base input output : BitVec 64) (rounds : Nat) : List Access :=
  [(base, some input), (base + 4, none)] ++
    (List.replicate rounds (iterationTrace base)).flatten ++ finishTrace base output

theorem image_decode : words.map decode = instructions.map some := by
  decide +kernel

end Libp2p.VarintLength.ARM64
