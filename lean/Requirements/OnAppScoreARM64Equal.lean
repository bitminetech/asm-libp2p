import Requirements.OnAppScoreARM64
import Proofs.MplexHeaderARM64


namespace Libp2p.OnAppScore.ARM64

open Arm64
open MplexHeader (Span)
open MplexHeader.ARM64.Memory (Agree)
open VarintLength.ARM64 (ambient applyStateWrites)

variable [placement : Placement] [peerPlacement : Peer.ARM64.Placement]

abbrev Run (base : Val) (s : State) (g : Peer.Geometry) (t : State) : Prop :=
  Retires base (fullTrace base s g) s t

def ReferenceEffect (s t : State) (g : Peer.Geometry) (extent : Nat) : Prop :=
  t.readReg64 .x0 = 0 ∧
    match update g (header s) ⟨handle s, bits s⟩ with
    | none => Agree t.mem s.mem (node s) extent
    | some (off, value) =>
      let p := node s + BitVec.ofNat 64 off
      t.mem.read64 p = value ∧
        ∀ a, Span (node s) extent a → ¬ Span p 8 a → t.mem.cells a = s.mem.cells a

def Authorized (s : State) (g : Peer.Geometry) (extent : Nat) (p : Val) (n : Nat) (w : Bool) : Prop :=
  (n = 8 ∧ ∃ i : Fin 16, p = stack s + BitVec.ofNat 64 (8 * i.val)) ∨
  (n = 8 ∧ if w then result s g ≠ 0 ∧ p = scoreAddress s g else
    p = input s ∨ p = input s + 8 ∨
      ∃ off, off + 8 ≤ extent ∧ off % 8 = 0 ∧ p = node s + BitVec.ofNat 64 off) ∨
  (n = 4 ∧ ¬ w ∧ ∃ off, off + 4 ≤ extent ∧ off % 8 = 4 ∧ p = node s + BitVec.ofNat 64 off)

def ReferenceClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ t, Run base s g t ∧ ReferenceEffect s t g extent

def ABIClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ t, Run base s g t ∧ t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status ∧
    (∀ r : BitVec 5, 19 ≤ r.toNat → t.readReg64 (.gpr r) = s.readReg64 (.gpr r))

def MemoryClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ t, Run base s g t ∧
    (∀ a, ¬ Span (stack s) 128 a →
      (result s g = 0 ∨ ¬ Span (scoreAddress s g) 8 a) → t.mem.cells a = s.mem.cells a) ∧
    (∀ a, t.mem.perm a = s.mem.perm a) ∧
    ∀ e ∈ fullTrace base s g, ∀ p n w, (p,n,w) ∈ e.2 → Authorized s g extent p n w

def TerminationClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ t, Run base s g t ∧ t.pc = s.readReg64 .lr ∧
    (∀ e ∈ fullTrace base s g, e.1 ≠ s.readReg64 .lr) ∧
    ∀ other, Run base s g other → other = t

def ConcurrencyClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∀ slots : List (List PeerWrite),
    slots.length = (fullTrace base s g).length + 1 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true) →
    (∀ w ∈ slots.flatten, ∀ event ∈ fullTrace base s g, Peer.ARM64.PeerSafe event w.1) →
    ∃ t, Run base s g t ∧ ReferenceEffect s t g extent ∧
      Interleaves base s (fullTrace base s g) slots (applyStateWrites t slots.flatten)

def PublicTraceClaim : Prop := ∀ base s t extent g,
  Entry base s extent g → Entry base t extent g →
  node s = node t → input s = input t → s.sp = t.sp → handle s = handle t →
  (Slot.Handle.index (handle s) < g.count →
    header s (g.start + Slot.Handle.index (handle s) * Peer.stride) =
    header t (g.start + Slot.Handle.index (handle t) * Peer.stride)) →
  ∃ sf tf, Run base s g sf ∧ Run base t g tf ∧ fullTrace base s g = fullTrace base t g

def DisclosureClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ t, Run base s g t ∧ ReferenceEffect s t g extent ∧ ambient t = ambient s

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 _ _ _ _ | .ldr .W64 .X64 _ _ _ | .str .X64 _ _
  | .addSubImm .W64 .ADD _ _ _ false | .addSubShift .W64 .ADD _ _ _ .LSL 0
  | .cbz .W64 false _ _ | .logicalShift .W64 .ORR .x0 .xzr .xzr .LSL 0
  | .bl _ | .ret .lr => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧ Peer.ARM64.TimingClaim ∧
  ∀ base s extent g, Entry base s extent g →
  ∃ t, Run base s g t ∧
    (fullTrace base s g).length = 10 + (if result s g = 0 then 0 else 4) +
      (Peer.ARM64.fullTrace (leaf base) (ready base s) g).length

def EffectsClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ t, Run base s g t ∧ t.trace = s.trace ∧ ambient t = ambient s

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

def PlacementClaim : Prop := ∀ a : Placement, ∀ b : Peer.ARM64.Placement, Discv5.Baseline.Equal (@requirements a b)

end Libp2p.OnAppScore.ARM64
