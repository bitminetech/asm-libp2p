import Requirements.AppStreamARM64

namespace Libp2p.AppStream.ARM64

open Arm64
open MplexHeader (Span)
open VarintLength.ARM64 (ambient applyStateWrites)

variable [placement : Placement] [streamPlacement : Stream.ARM64.Placement]

def Run (base : Val) (s : State) (g : Geometry) (final : State) : Prop :=
  Retires base (fullTrace base s g) s final

def ReferenceClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧ final.readReg64 .x0 = 0 ∧
    final.mem = finalMemory base s g ∧ final.mem.read64 (output s) = result s g

def ABIClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧ final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧
    final.status = s.status ∧ (∀ i : BitVec 5, 9 ≤ i.toNat → final.readReg64 (.gpr i) = s.readReg64 (.gpr i))

def MemoryClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧
    (∀ a, ¬ Span (wholeFrame s) 96 a → ¬ Span (output s) 8 a → final.mem.cells a = s.mem.cells a) ∧
    (∀ a, final.mem.perm a = s.mem.perm a) ∧
    (∀ e ∈ fullTrace base s g, ∀ p n w, (p,n,w) ∈ e.2 → AuthorizedAccess s extent p n w)

def TerminationClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧ final.pc = s.readReg64 .lr ∧
    (∀ e ∈ fullTrace base s g, e.1 ≠ s.readReg64 .lr) ∧
    ∀ other, Run base s g other → other = final

def ConcurrencyClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∀ slots : List (List PeerWrite),
    slots.length = (fullTrace base s g).length + 1 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true) →
    (∀ w ∈ slots.flatten, ∀ event ∈ fullTrace base s g, PeerSafe event w.1) →
    ∃ final, Run base s g final ∧ final.mem = finalMemory base s g ∧
      Interleaves base s (fullTrace base s g) slots (applyStateWrites final slots.flatten)

def PublicTraceClaim : Prop := ∀ base s t extent g,
  Entry base s extent g → Entry base t extent g →
  node s = node t → input s = input t → output s = output t → s.sp = t.sp →
  handle s = handle t →
  (∀ off, off + 8 ≤ extent → off % 8 = 0 → wordAt s off = wordAt t off) →
  ∃ sf tf, Run base s g sf ∧ Run base t g tf ∧ fullTrace base s g = fullTrace base t g

def DisclosureClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧ final.readReg64 .x0 = 0 ∧
    final.mem = finalMemory base s g ∧ ambient final = ambient s

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 _ _ _ _ | .ldr _ _ _ _ _ | .str _ _ _ => true
  | .addSubImm .W64 .ADD _ _ _ false | .addSubImm .W64 .SUBS .xzr _ _ false
  | .addSubShift .W64 .ADD _ _ _ .LSL 0
  | .cbz .W64 false _ _ | .bCond .NE _ | .tbz .W32 true _ 7 _
  | .moveWide _ _ _ _ _ | .bl _ | .ret .lr => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  Stream.ARM64.instructions.all Stream.ARM64.timingSafe = true ∧
  Slot.ARM64.instructions.all Slot.ARM64.timingSafe = true ∧
  ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧
    (fullTrace base s g).length = 5 + (Stream.ARM64.fullTrace (leaf base) (invoke base s) g).length +
      (if live s g = 0 then 7 else
        if wordAt s (live s g + kindField) ≠ applicationKind then 12 else
          if reported (wordAt s (live s g + flagsField)) then 13 else 14)

def EffectsClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ final, Run base s g final ∧ final.trace = s.trace ∧ ambient final = ambient s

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

def PlacementClaim : Prop := ∀ (p : Placement) (inner : Stream.ARM64.Placement),
  Discv5.Baseline.Equal (@placedRequirements p inner)

abbrev fixedPlacement : Placement := ⟨-36080, by decide +kernel⟩
abbrev fixedStream : Stream.ARM64.Placement := ⟨-144, by decide +kernel⟩

def requirements := @placedRequirements fixedPlacement fixedStream

end Libp2p.AppStream.ARM64
