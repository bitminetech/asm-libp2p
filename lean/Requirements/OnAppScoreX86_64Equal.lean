import Requirements.OnAppScoreX86_64
import Proofs.MplexHeaderX86_64

namespace Libp2p.OnAppScore.X86_64

open X86
open MplexHeader (Span)
open MplexHeader.X86_64.Memory (Agree)
open VarintLength.X86_64 (ambient applyStateWrites StateEq)

variable [placement : Placement] [peerPlacement : Peer.X86_64.Placement]

abbrev Run (base : Val) (s : Cpu) (g : Peer.Geometry) (t : Cpu) : Prop :=
  Retires base (fullTrace base s g) s t

def ReferenceEffect (s t : Cpu) (g : Peer.Geometry) (extent : Nat) : Prop :=
  t.regs.rax = 0 ∧ match update g (header s) ⟨handle s, bits s⟩ with
    | none => Agree t.mem s.mem (node s) extent
    | some (off, v) =>
      let p := node s + BitVec.ofNat 64 off
      t.mem.readSize .q p = v ∧ ∀ a, Span (node s) extent a → ¬ Span p 8 a →
        t.mem.read a = s.mem.read a

def Authorized (s : Cpu) (g : Peer.Geometry) (extent : Nat) (write : Bool) (p : Val) (n : Nat) : Prop :=
  (n = 8 ∧ Span (stack s) (if write then 153 else 161) p) ∨
  (n = 8 ∧ if write then result s g ≠ 0 ∧ p = scoreAddress s g else
    p = input s ∨ p = input s + 8 ∨
      ∃ off, off + 8 ≤ extent ∧ off % 8 = 0 ∧ p = node s + BitVec.ofNat 64 off) ∨
  (write = false ∧ n = 4 ∧ ∃ off, off + 4 ≤ extent ∧ off % 4 = 0 ∧
    p = node s + BitVec.ofNat 64 off)

def Preserved (r : GPR) : Prop := r ∈ ([.rbx,.rbp,.r12,.r13,.r14,.r15] : List GPR)

def CodeSafe (base a : Val) : Prop :=
  ¬ Span base image.length a ∧ Peer.X86_64.CodeSafe (leaf base) a

abbrev PeerWrite := Val × BitVec 8

inductive Interleaves (base : Val) : Cpu → List Event → List (List PeerWrite) → Cpu → Prop where
  | done (s : Cpu) (tail : List PeerWrite) :
      Interleaves base s [] [tail] (applyStateWrites s tail)
  | cpu : Step base (applyStateWrites s batch) after event →
      Interleaves base after trace slots final →
      Interleaves base s (event :: trace) (batch :: slots) final

def ReferenceClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ t, Run base s g t ∧ ReferenceEffect s t g extent

def ABIClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ t, Run base s g t ∧ t.rip = ret s ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none ∧
    ∀ r, Preserved r → t.regs.get r = s.regs.get r

def MemoryClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ t, Run base s g t ∧
    (∀ a, ¬ Span (stack s) 160 a →
      (result s g = 0 ∨ ¬ Span (scoreAddress s g) 8 a) → t.mem.read a = s.mem.read a) ∧
    ∀ event ∈ fullTrace base s g, ∀ w p n, (w,p,n) ∈ event.2 → Authorized s g extent w p n

def TerminationClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ t, Run base s g t ∧ t.rip = ret s ∧
    (∀ event ∈ fullTrace base s g, event.1 ≠ ret s) ∧
    ∀ other, Run base s g other → other = t

def ConcurrencyClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∀ slots : List (List PeerWrite),
    slots.length = (fullTrace base s g).length + 1 →
    (∀ w ∈ slots.flatten, canonical w.1 = true ∧ CodeSafe base w.1) →
    (∀ w ∈ slots.flatten, ∀ event ∈ fullTrace base s g, Peer.X86_64.PeerSafe event w.1) →
    ∃ t, Run base s g t ∧ ReferenceEffect s t g extent ∧
      ∃ final, Interleaves base s (fullTrace base s g) slots final ∧
        StateEq (applyStateWrites t slots.flatten) final

def PublicTraceClaim : Prop := ∀ base s t extent g,
  Entry base s extent g → Entry base t extent g →
  node s = node t → input s = input t → s.regs.rsp = t.regs.rsp → handle s = handle t →
  (Slot.Handle.index (handle s) < g.count →
    header s (g.start + Slot.Handle.index (handle s) * Peer.stride) =
    header t (g.start + Slot.Handle.index (handle t) * Peer.stride)) →
  ∃ sf tf, Run base s g sf ∧ Run base t g tf ∧ fullTrace base s g = fullTrace base t g

def DisclosureClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ t, Run base s g t ∧ ReferenceEffect s t g extent ∧ ambient t = ambient s

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .bin .sub .q (.reg .rsp) (.imm _) | .bin .add .q (.reg .rsp) (.imm _)
  | .bin .test .q (.reg .rax) (.reg .rax) | .bin .add .q (.reg .rax) (.mem _)
  | .bin .xor .d (.reg .rax) (.reg .rax)
  | .mov .q _ _ | .lea .q _ _ | .call (.rel _) | .jcc .e _ | .ret => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧ Peer.X86_64.TimingClaim ∧
  ∀ base s extent g, Entry base s extent g →
  ∃ t, Run base s g t ∧
    (fullTrace base s g).length = 11 + (if result s g = 0 then 0 else 4) +
      (Peer.X86_64.trace (leaf base) (ready base s) g).length

def EffectsClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ t, Run base s g t ∧ t.oracle.bits = s.oracle.bits ∧ ambient t = ambient s

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

def PlacementClaim : Prop := ∀ a : Placement, ∀ b : Peer.X86_64.Placement, Discv5.Baseline.Equal (@requirements a b)

end Libp2p.OnAppScore.X86_64
