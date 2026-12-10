import Models.YamuxHeaderARM64
import Models.VarintLengthARM64

namespace Libp2p.YamuxHeader.ARM64
open Arm64

/-- The peer-store operation and generic memory lemmas are shared with the
    varint-length schedule, rather than defining another concurrent machine. -/
abbrev patchState := Libp2p.VarintLength.ARM64.patchState


/-- Observation records the actual width of each memory instruction. -/
abbrev Access := BitVec 64 × Option (BitVec 64 × Nat)

def observe (s : State) (i : Instr) : Access :=
  (s.pc, match i with
    | .ldr _ _ _ _ mode => some ((evalAddrMode s mode).1, 8)
    | .str .B8 _ mode => some ((evalAddrMode s mode).1, 1)
    | .str .H16 _ mode => some ((evalAddrMode s mode).1, 2)
    | .str .W32 _ mode => some ((evalAddrMode s mode).1, 4)
    | _ => none)

def accessGranted (s : State) (i : Instr) : Prop :=
  match i with
  | .ldr _ _ _ _ mode => s.mem.canRead (evalAddrMode s mode).1 8 = true
  | .str .B8 _ mode => s.mem.canWrite (evalAddrMode s mode).1 1 = true
  | .str .H16 _ mode => s.mem.canWrite (evalAddrMode s mode).1 2 = true
  | .str .W32 _ mode => s.mem.canWrite (evalAddrMode s mode).1 4 = true
  | _ => True

/-- Observed CPU transitions retain the exact decoded footprint width. -/
inductive ObservedStep (p : Program) : State → State → Access → Prop
  | exec {s : State} {i : Instr} (running : s.status = .Running)
      (fetched : p.fetchMem s.mem s.pc = some i) (leaf : i ∈ instructions)
      (grant : accessGranted s i) : ObservedStep p s (p.evalInst i s) (observe s i)

inductive ObservedRetires (p : Program) : List Access → State → State → Prop
  | done (s : State) : ObservedRetires p [] s s
  | next {event trace initial after final} : ObservedStep p initial after event →
      ObservedRetires p trace after final → ObservedRetires p (event :: trace) initial final

inductive Interleaves (p : Program) : List Access → State → State → Prop
  | done (s : State) : Interleaves p [] s s
  | cpu {event trace initial after final} : ObservedStep p initial after event →
      Interleaves p trace after final → Interleaves p (event :: trace) initial final
  | peer {trace initial final} (a : BitVec 64) (b : BitVec 8)
      (code : ∀ event ∈ trace, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ a)
      (data : ∀ event ∈ trace, ∀ p n, event.2 = some (p, n) →
        ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ a) :
      Interleaves p trace (patchState initial a b) final → Interleaves p trace initial final

/-- Public code and buffer addresses determine the complete observation trace. -/
def callTrace (base : BitVec 64) (s : State) : List Access :=
  [(base + 0, some (s.readReg64 .x0, 8)), (base + 4, some (s.readReg64 .x1, 8)),
   (base + 8, some (s.readReg64 .x2, 8)), (base + 12, some (s.readReg64 .x3, 8)),
   (base + 16, some (s.readReg64 .x4, 1)), (base + 20, some (s.readReg64 .x4 + 1, 1)),
   (base + 24, none), (base + 28, some (s.readReg64 .x4 + 2, 2)), (base + 32, none),
   (base + 36, some (s.readReg64 .x4 + 4, 4)), (base + 40, none),
   (base + 44, some (s.readReg64 .x4 + 8, 4)), (base + 48, none), (base + 52, none)]

/-- Explicit timing-model allowlist; no latency claim is made outside this model. -/
def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) => true
  | .str .B8 _ (.Offset _ _) | .str .H16 _ (.Offset _ _) | .str .W32 _ (.Offset _ _) => true
  | .dataProc1 .W32 .REV16 _ _ | .dataProc1 .W32 .REV _ _ => true
  | .moveWide .W64 .MOVZ _ _ _ | .ret _ => true
  | _ => false

end Libp2p.YamuxHeader.ARM64
