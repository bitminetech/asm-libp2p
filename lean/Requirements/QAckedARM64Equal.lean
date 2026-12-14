import Requirements.QAckedARM64
import Requirements.QStreamOfARM64Equal
import Proofs.Baseline

namespace Libp2p.QAcked.ARM64

open Arm64
open MplexHeader (Span)
open VarintLength.ARM64 (ambient applyStateWrites)

variable [placement : Placement]

def Run (base : Val) (s : State) (q : QStreamOf.Lookup) (final : State) : Prop :=
  Retires base (fullTrace base s q) s final

def AuthorizedAccess (s : State) (q : QStreamOf.Lookup) (p : Val) (n : Nat) (w : Bool) : Prop :=
  (n = 8 ∧ ∃ i : Fin 14, p = slot s i) ∨
  (n = 8 ∧ w = false ∧ (p = ack s ∨ p = ack s + 8#64)) ∨
  (w = false ∧ (n = 4 ∨ n = 8) ∧ ∃ offset, offset + n ≤ q.extent ∧ offset % n = 0 ∧
    p = field s offset) ∨
  (w = true ∧ n = 8 ∧ q.result ≠ 0 ∧ p = flight s q)

def ReferenceClaim : Prop := ∀ base s q, Entry base s q →
  ∃ final, Run base s q final ∧ final.readReg64 .x0 = 0 ∧ final.mem = referenceMemory s q

def ABIClaim : Prop := ∀ base s q, Entry base s q →
  ∃ final, Run base s q final ∧ final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧
    final.status = s.status ∧ (∀ i : BitVec 5, 18 ≤ i.toNat → final.readReg64 (.gpr i) = s.readReg64 (.gpr i))

def MemoryClaim : Prop := ∀ base s q, Entry base s q →
  ∃ final, Run base s q final ∧
    (∀ a, ¬ Span (frame s) 112 a → (q.result ≠ 0 → ¬ Span (flight s q) 8 a) →
      final.mem.cells a = s.mem.cells a) ∧
    (∀ a, final.mem.perm a = s.mem.perm a) ∧
    (∀ e ∈ fullTrace base s q, ∀ p n w, (p,n,w) ∈ e.2 → AuthorizedAccess s q p n w)

def TerminationClaim : Prop := ∀ base s q, Entry base s q →
  ∃ final, Run base s q final ∧ final.pc = s.readReg64 .lr ∧
    (∀ e ∈ fullTrace base s q, e.1 ≠ s.readReg64 .lr) ∧
    ∀ other, Run base s q other → other = final

def ConcurrencyClaim : Prop := ∀ base s q, Entry base s q →
  ∀ slots : List (List PeerWrite),
    slots.length = (fullTrace base s q).length + 1 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true) →
    (∀ w ∈ slots.flatten, ∀ event ∈ fullTrace base s q, PeerSafe event w.1) →
    ∃ final, Run base s q final ∧ final.mem = referenceMemory s q ∧
      Interleaves base s (fullTrace base s q) slots (applyStateWrites final slots.flatten)

def PublicTraceClaim : Prop := ∀ base s t q,
  Entry base s q → Entry base t q → node s = node t → ack s = ack t → s.sp = t.sp →
  ∃ sf tf, Run base s q sf ∧ Run base t q tf ∧ fullTrace base s q = fullTrace base t q

def DisclosureClaim : Prop := ∀ base s q, Entry base s q →
  ∃ final, Run base s q final ∧ final.readReg64 .x0 = 0 ∧
    final.mem = referenceMemory s q ∧ ambient final = ambient s

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ | .ldr .W64 .X64 false _ _ | .str .X64 _ _
  | .logicalShift .W64 .ORR _ _ _ .LSL 0 | .cbz .W64 false _ _
  | .condSelect .W64 .CSEL _ _ _ .CC
  | .addSubShift .W64 _ _ _ _ .LSL 0 | .addSubImm .W64 .ADD _ _ _ false
  | .moveWide .W64 .MOVZ _ _ _ | .bl _ | .ret .lr => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  QStreamOf.ARM64.instructions.all QStreamOf.ARM64.timingSafe = true ∧
  ∀ base s q, Entry base s q →
  ∃ final, Run base s q final ∧
    (fullTrace base s q).length = 25 + (if q.result = 0 then 0 else 7) + (QStreamOf.ARM64.path q).length ∧
    (QStreamOf.ARM64.path q).length ≤ 23

def EffectsClaim : Prop := ∀ base s q, Entry base s q →
  ∃ final, Run base s q final ∧ final.trace = s.trace ∧ ambient final = ambient s

def placedRequirements : Discv5.Baseline.Requirements where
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

def PlacementClaim : Prop := ∀ p : Placement, Discv5.Baseline.Equal (@placedRequirements p)

abbrev fixedPlacement : Placement := ⟨-2624, by decide +kernel⟩

def requirements := @placedRequirements fixedPlacement

end Libp2p.QAcked.ARM64
