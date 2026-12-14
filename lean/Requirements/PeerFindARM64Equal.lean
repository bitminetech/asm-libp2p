import Requirements.PeerFindARM64Policy

namespace Libp2p.PeerFind.ARM64
open Arm64
open MplexHeader (Span)
open ByteEquality.ARM64 (Event)
open VarintLength.ARM64 (StepsN applyStateWrites ambient)
open Copy.ARM64 (Peer Spares)

def ResultOK (s t : State) (table : Nat) (id : PeerID) (es : List Entry) : Prop :=
  t.readReg64 .x0 = 0#64 ∧
  t.mem.read64 (s.readReg64 output) = BitVec.ofNat 64 (reference id table es)

def ABI (s t : State) : Prop :=
  t.pc = s.readReg64 .lr ∧ t.status = s.status ∧ t.sp = s.sp ∧
  ambient t = ambient s ∧
  ∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat ≤ 30 → t.regs.read i = s.regs.read i

def Outside (s t : State) : Prop :=
  ∀ a, ¬ Span (below (frame s)) 176 a → ¬ Span (s.readReg64 output) 8 a →
    t.mem.cells a = s.mem.cells a

def ReferenceClaim : Prop := ∀ base s extent table id es, Boundary base s extent table id es →
  ∃ t events, Run base events s t ∧ ResultOK s t table id es

def ABIClaim : Prop := ∀ base s extent table id es, Boundary base s extent table id es →
  ∃ t events, Run base events s t ∧ ABI s t

def MemoryClaim : Prop := ∀ base s extent table id es, Boundary base s extent table id es →
  ∃ t events, Run base events s t ∧ Confined s extent events ∧ Outside s t ∧
    (∀ a, t.mem.perm a = s.mem.perm a) ∧
    (∀ a, Span (s.readReg64 .x0) extent a ∨ Span (s.readReg64 .x1) 48 a ∨
      Span (s.readReg64 inputLength) 8 a → t.mem.cells a = s.mem.cells a)

def TerminationClaim : Prop := ∀ base s extent table id es, Boundary base s extent table id es →
  ∃ t events, Run base events s t ∧ StepsUntil (program base) (fun v => v.pc = s.readReg64 .lr) s t ∧
    t.pc = s.readReg64 .lr ∧ StepsN (program base) events.length s t ∧
    events.length ≤ 395 * es.length + 25 ∧
    (∀ other, StepsN (program base) events.length s other → other = t)

/-- Finite peer writes spare every instruction, its operands and the live result. -/
def PeerAllowed (s : State) (events : List Event) (w : Peer) : Prop :=
  s.mem.canWrite w.1 1 = true ∧ ¬ Span (s.readReg64 output) 8 w.1 ∧
  ¬ Span (s.readReg64 .lr) 4 w.1 ∧ ∀ e ∈ events, Spares w.1 e

def ConcurrencyClaim : Prop := ∀ base s extent table id es, Boundary base s extent table id es →
  ∃ t events, Run base events s t ∧ ABI s t ∧ ResultOK s t table id es ∧
    ∀ slots : List (List Peer), slots.length = events.length + 1 →
      (∀ w ∈ slots.flatten, PeerAllowed s events w) →
      Scheduled base slots events s (applyStateWrites t slots.flatten) ∧
      ResultOK s (applyStateWrites t slots.flatten) table id es ∧
      ABI s (applyStateWrites t slots.flatten)

def PublicTraceClaim : Prop := ∀ base s t extent table x y xs ys,
  Boundary base s extent table x xs → Boundary base t extent table y ys →
  SamePlacement s t → SameID x y → SameRecords xs ys →
  ∃ u v events, Run base events s u ∧ Run base events t v ∧
    u.mem.read64 (s.readReg64 output) = v.mem.read64 (t.readReg64 output)

def DisclosureClaim : Prop := ∀ base s extent table id es, Boundary base s extent table id es →
  ∃ t events, Run base events s t ∧ ResultOK s t table id es ∧ ABI s t ∧ Outside s t

def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .ldr .W32 .W32 false _ (.Offset _ _)
  | .ldp .W64 false _ _ (.Offset _ _) | .ldp .W64 false _ _ (.PostIndex .sp _)
  | .stp .W64 _ _ (.Offset _ _) | .stp .W64 _ _ (.PreIndex .sp _)
  | .str .X64 _ (.Offset _ _) | .cbz _ false _ _ | .b _ | .bl _
  | .addSubShift .W64 _ _ _ _ .LSL 0 | .addSubImm .W64 _ _ _ _ false
  | .logicalShift .W64 .ORR _ .xzr _ .LSL 0 | .moveWide .W64 .MOVZ _ _ 0
  | .ret .lr => true
  | _ => false

def TimingClaim : Prop :=
  instructions.all timingSafe = true ∧
  ByteComparison.ARM64.instructions.all ByteComparison.ARM64.timingSafe = true ∧
  ByteEquality.ARM64.instructions.all ByteEquality.ARM64.timingSafe = true ∧ TerminationClaim

def EffectsClaim : Prop := ∀ base s extent table id es, Boundary base s extent table id es →
  ∃ t events, Run base events s t ∧ ambient t = ambient s ∧ t.trace = s.trace ∧ Outside s t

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

end Libp2p.PeerFind.ARM64
