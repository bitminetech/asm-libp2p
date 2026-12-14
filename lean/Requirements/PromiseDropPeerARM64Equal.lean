import Models.PromiseDropPeerARM64Contract
import Proofs.Baseline

namespace Libp2p.PromiseDropPeer.ARM64
open Arm64
open VarintLength.ARM64 (ambient StepsN applyStateWrites)

abbrev Contains := SeenDelivered.ARM64.Contains

def table (s : State) (offset : Nat) := s.readReg64 .x0 + BitVec.ofNat 64 offset
def peer (s : State) := s.mem.read64 (s.readReg64 .x1)

structure Entry (base : Word) (s : State) (extent offset : Nat) : Prop where
  geometry : Geometry (s.readReg64 .x0) (s.readReg64 .x1) extent offset
  loaded : HasImage base s.mem
  codeExtent : base.toNat + 60 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  stack : s.sp.toNat % 16 = 0
  returnOutside : ∀ i : Fin 15, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  returnExec : s.mem.canExec (s.readReg64 .lr) 4 = true
  query : s.mem.canRead (s.readReg64 .x1) 8 = true
  header : s.mem.canRead (s.readReg64 .x0 + 1440) 8 = true
  stored : s.mem.read64 (s.readReg64 .x0 + 1440) = BitVec.ofNat 64 offset
  separated : ∀ a, Contains (s.readReg64 .x0) extent a →
    ¬ Contains (s.readReg64 .x1) 8 a ∧ ¬ Contains base 60 a ∧ ¬ Contains (s.readReg64 .lr) 4 a
  grant : ScanGrant base (table s offset) capacity s.mem

def events (base : Word) (s : State) (o : Nat) :=
  entryTrace base (s.readReg64 .x0) (s.readReg64 .x1) ++ scanTrace s.mem base (peer s) (table s o) capacity

def Run (base : Word) (s : State) (o : Nat) (t : State) :=
  ObservedRun base s (events base s o) t

def Matches (s : State) (o : Nat) (t : State) : Prop :=
  t.readReg64 .x0 = status ∧ t.mem = sweep s.mem (peer s) (table s o) capacity s.mem ∧
  ∀ i < capacity, let a := record (table s o) i
    t.mem.read64 a = afterDeparture (peer s) (s.mem.read64 a)

def ReferenceClaim : Prop := ∀ base s n o, Entry base s n o → ∃ t, Run base s o t ∧ Matches s o t

def ABIClaim : Prop := ∀ base s n o, Entry base s n o → ∃ t, Run base s o t ∧
  t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status ∧
  ∀ i : BitVec 5, i ∉ [0,1,2,3,4,5] → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def Row (s : State) (o : Nat) (a : Word) := ∃ i < capacity, a = record (table s o) i

def Allowed (s : State) (o : Nat) : Access → Prop
  | .read a n => n = 8 ∧ (a = s.readReg64 .x1 ∨ a = s.readReg64 .x0 + 1440 ∨ Row s o a)
  | .write a n => n = 8 ∧ Row s o a

def MemoryClaim : Prop := ∀ base s n o, Entry base s n o → ∃ t, Run base s o t ∧
  (∀ e ∈ events base s o, ∀ a ∈ e.2, Allowed s o a) ∧
  (∀ a, Row s o a → ∀ i : Fin 8, Contains (s.readReg64 .x0) n (a + BitVec.ofNat 64 i.val)) ∧
  (∀ a, (∀ p, Row s o p → ¬ Contains p 8 a) → t.mem.cells a = s.mem.cells a) ∧
  (∀ a, t.mem.perm a = s.mem.perm a)

def TerminationClaim : Prop := ∀ base s n o, Entry base s n o → ∃ t, Run base s o t ∧
  (events base s o).length ≤ 8 * capacity + 8 ∧ StepsN (program base) (events base s o).length s t ∧
  t.pc = s.readReg64 .lr ∧ (∀ other, StepsN (program base) (events base s o).length s other → other = t) ∧
  ∀ e ∈ events base s o, e.1 ≠ s.readReg64 .lr

def ConcurrencyClaim : Prop := ∀ base s n o, Entry base s n o →
  ∀ slots : List (List Write), slots.length = (events base s o).length + 1 →
    Disjoint slots.flatten (events base s o) →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true ∧ ¬Contains (s.readReg64 .lr) 4 w.1 ∧
      ¬Contains (s.readReg64 .x0) n w.1 ∧ ¬Contains (s.readReg64 .x1) 8 w.1) →
    ∃ t, Run base s o t ∧ Matches s o t ∧
      Interleaves base s (events base s o) (applyStateWrites t slots.flatten) ∧
      ∀ a, Contains (s.readReg64 .x0) n a → (applyStateWrites t slots.flatten).mem.cells a = t.mem.cells a

def PublicTraceClaim : Prop := ∀ base s t n o, Entry base s n o → Entry base t n o →
  s.readReg64 .x0 = t.readReg64 .x0 → s.readReg64 .x1 = t.readReg64 .x1 →
  (∀ i < capacity, s.mem.read64 (record (table s o) i) = peer s ↔
                    t.mem.read64 (record (table s o) i) = peer t) →
  ∃ u v, Run base s o u ∧ Run base t o v ∧ events base s o = events base t o

def DisclosureClaim : Prop := ∀ base s n o, Entry base s n o →
  ∃ t, Run base s o t ∧ Matches s o t ∧ ambient t = ambient s

def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .str .X64 _ (.Offset _ _)
  | .cbz .W64 false _ _ | .bCond .NE _ | .b _ | .ret .lr
  | .addSubShift .W64 .SUBS _ _ _ .LSL 0 | .addSubShift .W64 .ADD _ _ _ .LSL 0
  | .addSubImm .W64 .SUB _ _ _ false | .addSubImm .W64 .ADD _ _ _ false
  | .moveWide .W64 .MOVZ _ _ _ | .moveWide .W64 .MOVN _ _ _ => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧ TerminationClaim
def EffectsClaim : Prop := ∀ base s n o, Entry base s n o →
  ∃ t, Run base s o t ∧ t.trace = s.trace ∧ ambient t = ambient s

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
  effects := EffectsClaim

end Libp2p.PromiseDropPeer.ARM64
