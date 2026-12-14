import Requirements.PeerFindX86_64Boundary

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

open MplexHeader (Span)
open ByteEquality.X86_64 (Access Fits access)
open Discv5.Baseline (Region)

def InBounds (s : Cpu) (extent : Nat) (a : Access) : Prop :=
  if a.1 then Fits ⟨bottom s,176⟩ a ∨ Fits ⟨s.regs.rcx,8⟩ a
  else Fits ⟨bottom s,184⟩ a ∨ Fits ⟨s.regs.rdi,extent⟩ a ∨
    Fits ⟨s.regs.rsi,48⟩ a ∨ Fits ⟨s.regs.rdx,8⟩ a

def Confined (s : Cpu) (extent : Nat) (events : List Observation) : Prop :=
  ∀ e ∈ events, ∀ a ∈ access e, InBounds s extent a

structure SamePlacement (s t : Cpu) : Prop where
  node : s.regs.rdi = t.regs.rdi
  query : s.regs.rsi = t.regs.rsi
  size : s.regs.rdx = t.regs.rdx
  output : s.regs.rcx = t.regs.rcx
  stack : s.regs.rsp = t.regs.rsp

def prefixBytes (id : PeerID) :=
  EthLib.Base.readBytes id.bytes 0 id.length (by simpa [id.sizeFits] using id.lengthFits)

structure SameID (x y : PeerID) : Prop where
  length : x.length = y.length
  bytes : (prefixBytes x).toArray = (prefixBytes y).toArray

def SameRecords : List Entry → List Entry → Prop
  | [], [] => True
  | x :: xs, y :: ys =>
    (x.occupancy = 0#32 ↔ y.occupancy = 0#32) ∧
    (x.occupancy ≠ 0#32 → SameID x.id y.id) ∧ SameRecords xs ys
  | _, _ => False

def ReferenceClaim : Prop := ∀ base s extent table id es, Boundary base s extent table id es →
  ∃ t events, Run base events s t ∧ ResultOK s t table id es

def ABIClaim : Prop := ∀ base s extent table id es, Boundary base s extent table id es →
  ∃ t events, Run base events s t ∧ ABI s t

def MemoryClaim : Prop := ∀ base s extent table id es, Boundary base s extent table id es →
  ∃ t events, Run base events s t ∧ Confined s extent events ∧ Outside s t ∧
    Region.Valid ⟨bottom s,184⟩ ∧
    (∀ a, Span s.regs.rdi extent a ∨ Span s.regs.rsi 48 a ∨ Span s.regs.rdx 8 a →
      t.mem.read a = s.mem.read a)

def TerminationClaim : Prop := ∀ base s extent table id es, Boundary base s extent table id es →
  ∃ t events, Run base events s t ∧ Execution base events s t ∧
    t.rip = returnPC s ∧ t.ms = none ∧ events.length ≤ 497 * es.length + 27

def PeerAllowed (base : Val) (s : Cpu) (events : List Observation) (w : Peer) : Prop :=
  SparesCode base w ∧ ¬ Span s.regs.rcx 8 w.1 ∧ ∀ e ∈ events, Spares w e

def ConcurrencyClaim : Prop := ∀ base s extent table id es, Boundary base s extent table id es →
  ∃ t events, Run base events s t ∧ ABI s t ∧ ResultOK s t table id es ∧
    ∀ slots : List (List Peer), slots.length = events.length + 1 →
      (∀ w ∈ slots.flatten, PeerAllowed base s events w) →
      ∃ u, Scheduled base slots events s u ∧ StateEq (applyStateWrites t slots.flatten) u ∧
        ResultOK s u table id es ∧ ABI s u

def PublicTraceClaim : Prop := ∀ base s t extent table x y xs ys,
  Boundary base s extent table x xs → Boundary base t extent table y ys →
  SamePlacement s t → SameID x y → SameRecords xs ys →
  ∃ u v events, Run base events s u ∧ Run base events t v ∧
    u.mem.readSize .q s.regs.rcx = v.mem.readSize .q t.regs.rcx

def DisclosureClaim : Prop := ∀ base s extent table id es, Boundary base s extent table id es →
  ∃ t events, Run base events s t ∧ ResultOK s t table id es ∧ ABI s t ∧ Outside s t

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .mov .. | .lea .. | .bin .xor .. | .bin .cmp .. | .bin .test .. | .bin .add ..
  | .bin .sub .. | .un .dec .. | .jcc .. | .jmp .. | .push .. | .pop .. | .call .. | .ret => true
  | _ => false

def TimingClaim : Prop :=
  instructions.all timingSafe = true ∧
  ByteComparison.X86_64.instructions.all ByteComparison.X86_64.timingSafe = true ∧
  ByteEquality.X86_64.instructions.all ByteEquality.X86_64.timingSafe = true ∧ TerminationClaim

def EffectsClaim : Prop := ∀ base s extent table id es, Boundary base s extent table id es →
  ∃ t events, Run base events s t ∧ VarintLength.X86_64.ambient t = VarintLength.X86_64.ambient s ∧
    t.ms = none ∧ Outside s t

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

end Libp2p.PeerFind.X86_64
