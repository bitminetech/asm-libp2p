import Models.IdxAddARM64Contract
import Proofs.Baseline

namespace Libp2p.IdxAdd.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (StepsN ambient applyStateWrites)

def output (s : State) (q : Request) (cells : Cells) := slot (s.readReg64 .x0) (target q cells)

def expected (s : State) (q : Request) (cells : Cells) : Memory :=
  s.mem.write32 (output s q cells) (reference q cells (target q cells))

def Run (base : Word) (s final : State) (q : Request) (cells : Cells) : Prop :=
  ObservedRun base s (events base s q cells) final

def ReferenceClaim : Prop := ∀ base s q cells,
  CallBoundary base s q cells →
  ∃ final, Run base s final q cells ∧ final.readReg64 .x0 = 0#64 ∧
    final.mem = expected s q cells

def ABIClaim : Prop := ∀ base s q cells,
  CallBoundary base s q cells →
  ∃ final, Run base s final q cells ∧ final.pc = s.readReg64 .lr ∧
    final.sp = s.sp ∧ final.status = s.status ∧
    ∀ i : BitVec 5, i ∉ [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5] →
      final.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def MemoryClaim : Prop := ∀ base s q cells,
  CallBoundary base s q cells →
  ∃ final, Run base s final q cells ∧
    (∀ a, ¬Contains (output s q cells) 4 a → final.mem.cells a = s.mem.cells a) ∧
    (∀ a, final.mem.perm a = s.mem.perm a) ∧
    (∀ event ∈ events base s q cells, ∀ p n,
      Access.read p n ∈ event.2 → ∀ j : Fin n,
        Contains (s.readReg64 .x0) (q.slots * 4) (p + BitVec.ofNat 64 j.val) ∨
        Contains (s.readReg64 .x1) 24 (p + BitVec.ofNat 64 j.val))

def TerminationClaim : Prop := ∀ base s q cells,
  CallBoundary base s q cells →
  ∃ final, Run base s final q cells ∧
    (events base s q cells).length ≤ 6 * q.slots + 457 ∧
    StepsN (program base) (events base s q cells).length s final ∧
    final.pc = s.readReg64 .lr ∧
    (∀ other, StepsN (program base) (events base s q cells).length s other → other = final) ∧
    (∀ event ∈ events base s q cells, event.1 ≠ s.readReg64 .lr)

def ConcurrencyClaim : Prop := ∀ base s q cells,
  CallBoundary base s q cells →
  ∀ slots : List (List Write), slots.length = (events base s q cells).length + 1 →
    Disjoint slots.flatten (events base s q cells) →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true ∧ ¬Contains (s.readReg64 .lr) 4 w.1) →
    ∃ serial, Run base s serial q cells ∧
      Interleaves base s (events base s q cells) (applyStateWrites serial slots.flatten) ∧
      ∀ j : Fin 4, let a := output s q cells + BitVec.ofNat 64 j.val
        (applyStateWrites serial slots.flatten).mem.cells a = serial.mem.cells a

def PublicTraceClaim : Prop := ∀ base s t q cells,
  CallBoundary base s q cells → CallBoundary base t q cells →
  s.readReg64 .x0 = t.readReg64 .x0 → s.readReg64 .x1 = t.readReg64 .x1 →
  ∃ left right, Run base s left q cells ∧ Run base t right q cells ∧
    events base s q cells = events base t q cells

def DisclosureClaim : Prop := ∀ base s q cells,
  CallBoundary base s q cells →
  ∃ final, Run base s final q cells ∧ final.readReg64 .x0 = 0#64 ∧
    final.mem = expected s q cells ∧
    ambient final = ambient s

def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .ldr .W32 .W32 false _ (.RegOffset _ _ .UXTX 2)
  | .str .W32 _ (.RegOffset _ _ .UXTX 2) | .cbz .W32 false _ _ | .bCond .NE _ | .b _
  | .addSubShift .W64 .ADD _ _ _ .LSL _ | .addSubShift .W64 .SUBS _ _ _ .LSL 0
  | .addSubImm .W32 .ADD _ _ _ false | .addSubImm .W64 .ADD _ _ _ false
  | .addSubImm .W64 .SUBS _ _ _ false | .moveWide .W64 .MOVZ _ _ _ | .ret .lr
  | .bitfield .W64 .UBFM _ _ 63 63 | .condSelect .W64 .CSEL _ _ _ .CS => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ∀ base s q cells, CallBoundary base s q cells →
    ∃ final, Run base s final q cells ∧
      StepsN (program base) (events base s q cells).length s final

def EffectsClaim : Prop := ∀ base s q cells,
  CallBoundary base s q cells →
  ∃ final, Run base s final q cells ∧ final.trace = s.trace ∧ ambient final = ambient s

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

end Libp2p.IdxAdd.ARM64
