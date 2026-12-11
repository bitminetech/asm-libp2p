import Requirements.ListOutboundARM64
import Proofs.Baseline

namespace Libp2p.ListOutbound.ARM64
open Arm64

def Run (base : Address) (s t : State) : Prop := FetchedTrace base (callTrace base s) s t

def ReferenceClaim : Prop := ∀ base count extent s, Entry base count extent s →
  ∀ (list : List UInt32) (table : List (BitVec 64)),
    list[(indexWord s).toNat]? = some (UInt32.ofBitVec (s.mem.read32 (listCell s))) →
    table[(peerNumber s).toNat]? = some (s.mem.read64 (flagsAddress s)) →
    ∃ t, Run base s t ∧
      (lookup list table (indexWord s).toNat).map
        (fun flag => s.mem.write64 (s.readReg64 x3) (outcome flag)) = some t.mem

def ABIClaim : Prop := ∀ base count extent s, Entry base count extent s →
  ∃ t, Run base s t ∧ t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.pstate = s.pstate ∧
    t.readReg64 .x0 = 0#64 ∧
    ∀ i : BitVec 5, i ≠ 0#5 → i ≠ 1#5 → i ≠ 2#5 →
      t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def MemoryClaim : Prop := ∀ base count extent s, Entry base count extent s →
  ∃ t, Run base s t ∧ (∀ a, ¬ Span (s.readReg64 x3) 8 a → t.mem.cells a = s.mem.cells a) ∧
    (∀ a, t.mem.perm a = s.mem.perm a) ∧
    ∀ event ∈ callTrace base s, ∀ access, event.2 = some access → ∀ i < access.size,
      let a := access.address + BitVec.ofNat 64 i
      if access.writes then Span (s.readReg64 x3) 8 a
      else Span (s.readReg64 .x1) 8 a ∨ Span (s.readReg64 .x0) extent a ∨
        Span (s.readReg64 x2) (stateBytes s) a

def TerminationClaim : Prop := ∀ base count extent s, Entry base count extent s →
  ∃ t, Run base s t ∧ StepsUntil (program base) (fun u => u.pc = s.readReg64 .lr) s t

def ConcurrencyClaim : Prop := ∀ base count extent s, Entry base count extent s →
  ∀ slots : List (List PeerWrite), slots.length = (callTrace base s).length + 1 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true ∧
      CodeApart w.1 (callTrace base s) ∧ DataApart w.1 (callTrace base s)) →
    ∃ t, Run base s t ∧ t.mem = resultMemory s ∧
      Interleaves base (callTrace base s) s (applyWrites t slots.flatten)

def PublicTraceClaim : Prop := ∀ base count extent s u,
  Entry base count extent s → Entry base count extent u →
  s.readReg64 .x1 = u.readReg64 .x1 → listCell s = listCell u →
  tableField s = tableField u → flagsAddress s = flagsAddress u →
  s.readReg64 x3 = u.readReg64 x3 →
  ∃ t v, Run base s t ∧ Run base u v ∧ callTrace base s = callTrace base u

def DisclosureClaim : Prop := ∀ base count extent s, Entry base count extent s →
  ∃ t, Run base s t ∧ t.mem = resultMemory s ∧ t.readReg64 .x0 = 0#64 ∧ t.pstate = s.pstate

def TimingClaim : Prop := ∀ base count extent s, Entry base count extent s →
  ∃ t, Run base s t ∧ (callTrace base s).length = 11

def EffectsClaim : Prop := ∀ base count extent s, Entry base count extent s →
  ∃ t, Run base s t ∧ t.trace = s.trace ∧ t.status = s.status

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

end Libp2p.ListOutbound.ARM64
