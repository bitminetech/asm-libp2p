import Proofs.Baseline
import Models.VarintLengthARM64
import Proofs.VarintLength

namespace Libp2p.VarintLength.ARM64
open Arm64

/-- The caller owns both eight-byte extents during the call. External actors do
not access the output concurrently. The caller establishes alignment, extents,
separation, executable code identity and the normal ARM64 call boundary. -/
structure Entry (base : BitVec 64) (s : State) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.status = .Running
  pc : s.pc = base
  readable : s.mem.canRead (s.readReg64 .x0) 8 = true
  writable : s.mem.canWrite (s.readReg64 .x1) 8 = true
  inputAligned : (s.readReg64 .x0).toNat % 8 = 0
  outputAligned : (s.readReg64 .x1).toNat % 8 = 0
  stackAligned : s.sp.toNat % 16 = 0
  codeExtent : base.toNat + 40 ≤ 2^64
  returnOutside : ∀ i : Fin 10, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
  inputExtent : (s.readReg64 .x0).toNat + 8 ≤ 2^64
  outputExtent : (s.readReg64 .x1).toNat + 8 ≤ 2^64
  separate : ∀ (i j : Fin 8), s.readReg64 .x0 + BitVec.ofNat 64 i.val ≠ s.readReg64 .x1 + BitVec.ofNat 64 j.val
  codeSeparate : ∀ (i : Fin 10) (j : Fin 4) (k : Fin 8),
    base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠ s.readReg64 .x1 + BitVec.ofNat 64 k.val

def value (s : State) : Nat := reference (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0)))
def trace (base : BitVec 64) (s : State) : List Access :=
  callTrace base (s.readReg64 .x0) (s.readReg64 .x1) (value s - 1)
def Run (base : BitVec 64) (s final : State) : Prop := Retires (program base) (trace base s) s final

def ReferenceClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  final.mem = s.mem.write64 (s.readReg64 .x1) (BitVec.ofNat 64 (value s)) ∧
  final.mem.read64 (s.readReg64 .x1) = BitVec.ofNat 64 (value s) ∧ final.readReg64 .x0 = 0

def ABIClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧ final.status = s.status ∧
  (∀ i : BitVec 5, i ≠ 0#5 → i ≠ 2#5 → i ≠ 3#5 → final.regs.read i = s.regs.read i)

def MemoryClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  final.mem = s.mem.write64 (s.readReg64 .x1) (BitVec.ofNat 64 (value s)) ∧
  (∀ event ∈ trace base s, event.2 = none ∨ event.2 = some (s.readReg64 .x0) ∨ event.2 = some (s.readReg64 .x1))

def TerminationClaim : Prop := ∀ base s, Entry base s → ∃ final n, Run base s final ∧ n ≤ 52 ∧
  StepsN (program base) n s final ∧ (∀ other, StepsN (program base) n s other → other = final) ∧
  ∀ event ∈ trace base s, event.1 ≠ s.readReg64 .lr

def AmbientClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧ ambient final = ambient s

/-- Peer stores retain their order and are restricted by the ownership contract. -/
def applyWrites (m : Memory) (writes : List (BitVec 64 × BitVec 8)) : Memory :=
  writes.foldl (fun memory write => memory.write8 write.1 write.2) m

/-- Disjoint writable buffers may be updated in either order, and peer
writes outside an input leave its public value intact. These conditions apply
per byte and allow any number of calls to share a read-only input. -/
def ConcurrencyClaim : Prop := AmbientClaim ∧
  (∀ (m : Memory) (p q : BitVec 64) (v w : BitVec 64),
    (∀ i j : Fin 8, q + BitVec.ofNat 64 i.val ≠ p + BitVec.ofNat 64 j.val) →
    (m.write64 p v).write64 q w = (m.write64 q w).write64 p v) ∧
  (∀ (m : Memory) (p q : BitVec 64) (v : BitVec 64),
    (∀ i j : Fin 8, p + BitVec.ofNat 64 i.val ≠ q + BitVec.ofNat 64 j.val) →
    (m.write64 q v).read64 p = m.read64 p) ∧
  (∀ (m : Memory) (p : BitVec 64) (v : BitVec 64) writes,
    (∀ w ∈ writes, ∀ i : Fin 8, w.1 ≠ p + BitVec.ofNat 64 i.val) →
    (applyWrites m writes).write64 p v = applyWrites (m.write64 p v) writes) ∧
  (∀ (m : Memory) (p : BitVec 64) writes,
    (∀ w ∈ writes, ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ w.1) →
    (applyWrites m writes).read64 p = m.read64 p) ∧
  (∀ (base : BitVec 64) (s t : State) (events : List Access) (a : BitVec 64) (b : BitVec 8),
    Retires (program base) events s t →
    (∀ event ∈ events, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ a) →
    (∀ event ∈ events, ∀ p, event.2 = some p → ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ a) →
    Retires (program base) events (patchState s a b) (patchState t a b)) ∧
  (∀ (base : BitVec 64) (s mid t : State) (before after : List Access) (a : BitVec 64) (b : BitVec 8),
    Retires (program base) before s mid → Retires (program base) after mid t →
    (∀ event ∈ after, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ a) →
    (∀ event ∈ after, ∀ p, event.2 = some p → ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ a) →
    Interleaves (program base) (before ++ after) s (patchState t a b)) ∧
  (∀ (base : BitVec 64) (s t : State) (events : List Access)
    (slots : List (List (BitVec 64 × BitVec 8))),
    Retires (program base) events s t → slots.length = events.length + 1 →
    (∀ w ∈ slots.flatten, ∀ event ∈ events, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ w.1) →
    (∀ w ∈ slots.flatten, ∀ event ∈ events, ∀ p, event.2 = some p → ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ w.1) →
    Interleaves (program base) events s (applyStateWrites t slots.flatten))

/-- The value and both buffer addresses are public. The trace includes every
instruction fetch and every data access start; the only data instructions use
8-byte transfers. -/
def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t →
  s.readReg64 .x0 = t.readReg64 .x0 → s.readReg64 .x1 = t.readReg64 .x1 →
  s.mem.read64 (s.readReg64 .x0) = t.mem.read64 (t.readReg64 .x0) →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧ trace base s = trace base t

/-- At the architectural boundary only the reference output and public trace
are disclosed. Other memory and all ambient resources are framed. -/
def DisclosureClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  final.mem = s.mem.write64 (s.readReg64 .x1) (BitVec.ofNat 64 (value s)) ∧ ambient final = ambient s

/-- Under the declared target timing model, only the listed integer, branch,
load, store and return instructions are used. Timing claims are architectural:
there is no claim about cache, speculation or physical side channels. -/
def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) => true
  | .str .X64 _ (.Offset _ _) => true
  | .moveWide .W64 .MOVZ _ _ _ => true
  | .addSubImm .W64 .SUBS _ _ _ _ => true
  | .addSubImm .W64 .ADD _ _ _ _ => true
  | .bCond .CC _ => true
  | .bitfield .W64 .UBFM _ _ _ _ => true
  | .b _ => true
  | .ret _ => true
  | _ => false

def TimingClaim : Prop := words.length = 10 ∧ instructions.all timingSafe = true ∧
  ∀ base s, Entry base s → ∃ final n, Run base s final ∧ n ≤ 52 ∧ StepsN (program base) n s final

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := AmbientClaim

end Libp2p.VarintLength.ARM64
