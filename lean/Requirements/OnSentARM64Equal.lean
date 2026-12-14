import Requirements.OnSentARM64
import Requirements.ConnARM64Equal

namespace Libp2p.OnSent.ARM64

open Arm64
open MplexHeader (Span)
open VarintLength.ARM64 (ambient applyStateWrites)

def Run (base : Word) (s : State) (g : Conn.Geometry) (t : State) : Prop :=
  Retires base (fullTrace base s g) s t

def Changes (s : State) (g : Conn.Geometry) (p : Word) : Prop :=
  ∃ c, reference (request s g) (wordsAt s) = some c ∧ Span (stateWord s c.address) 8 p

def Authorized (s : State) (extent : Nat) (g : Conn.Geometry) (p : Word) (write : Bool) : Prop :=
  Span (s.sp - 96) 96 p ∨
    if write then Changes s g p else Span (node s) extent p ∨ Span (input s) eventBytes p

def PeerSafe (event : Access) (a : Word) : Prop :=
  ¬ Span event.1 4 a ∧ ∀ p n w, (p,n,w) ∈ event.2 → ¬ Span p n a

def Public (s t : State) (g : Conn.Geometry) : Prop :=
  node s = node t ∧ input s = input t ∧ s.sp = t.sp ∧
    (request s g).event.connection = (request t g).event.connection ∧
    ∀ i < g.count, wordsAt s (g.start + i * Conn.stride) = wordsAt t (g.start + i * Conn.stride)

def ReferenceClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ t, Run base s g t ∧ t.readReg64 .x0 = OnSent.status (reference (request s g) (wordsAt s)) ∧
    t.mem = finalMemory base s g

def ABIClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ t, Run base s g t ∧ t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status ∧
    ∀ i : BitVec 5, 19 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def MemoryClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ t, Run base s g t ∧
    (∀ e ∈ fullTrace base s g, ∀ p n w, (p,n,w) ∈ e.2 → ∀ i : Fin n,
      Authorized s extent g (p + BitVec.ofNat 64 i.val) w) ∧
    (∀ p, ¬ Span (s.sp - 96) 96 p → ¬ Changes s g p → t.mem.cells p = s.mem.cells p) ∧
    (∀ p, t.mem.perm p = s.mem.perm p)

def TerminationClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ t, Run base s g t ∧ t.pc = s.readReg64 .lr ∧
    (∀ e ∈ fullTrace base s g, e.1 ≠ s.readReg64 .lr) ∧
    ∀ other, Run base s g other → other = t

def ConcurrencyClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∀ slots : List (List PeerWrite),
    slots.length = (fullTrace base s g).length + 1 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true) →
    (∀ w ∈ slots.flatten, ∀ event ∈ fullTrace base s g, PeerSafe event w.1) →
    ∃ t, Run base s g t ∧ t.mem = finalMemory base s g ∧
      Interleaves base s (fullTrace base s g) slots (applyStateWrites t slots.flatten)

def PublicTraceClaim : Prop := ∀ base s t extent g,
  Entry base s extent g → Entry base t extent g → Public s t g →
  ∃ sf tf, Run base s g sf ∧ Run base t g tf ∧ fullTrace base s g = fullTrace base t g

def DisclosureClaim : Prop := ∀ base s extent g, Entry base s extent g →
  ∃ t, Run base s g t ∧ t.readReg64 .x0 = OnSent.status (reference (request s g) (wordsAt s)) ∧
    t.mem = finalMemory base s g ∧ ambient t = ambient s

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 _ _ _ _ | .ldr .W64 .X64 false _ _ | .str .X64 _ _
  | .addSubImm .W64 .ADD _ _ _ false | .addSubShift .W64 _ _ _ _ .LSL 0
  | .condSelect .W64 .CSEL _ _ _ .CC | .cbz .W64 false .x8 _
  | .moveWide .W64 .MOVZ _ _ _ | .bl _ | .b _ | .ret .lr => true
  | _ => false

def lookupLength (s : State) (g : Conn.Geometry) : Nat :=
  let handle := (request s g).event.connection
  let index := handle.toNat % 2^32
  if index < g.count then
    let hdr := wordsAt s (g.start + index * Conn.stride)
    13 + if hdr.toNat % 2^32 = handle.toNat / 2^32 then
      if hdr.toNat / 2^32 = 0 then 18 else 19
    else 16
  else 22

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  Conn.ARM64.instructions.all Conn.ARM64.timingSafe = true ∧
  Slot.ARM64.instructions.all Slot.ARM64.timingSafe = true ∧
  ∀ base s extent g, Entry base s extent g →
  ∃ t, Run base s g t ∧ (fullTrace base s g).length =
    lookupLength s g + (if (reference (request s g) (wordsAt s)).isSome then 20 else 11)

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

end Libp2p.OnSent.ARM64
