import Proofs.Baseline
import Models.ZeroX86_64Contract
import Models.VarintLengthX86_64Trace

namespace Libp2p.Zero.X86_64

open X86
open Libp2p.VarintPut.X86_64 (Observation)
open Libp2p.VarintLength.X86_64 (ambient)
open Discv5.Baseline (Region)

def descriptorRegion (s : Cpu) : Region := ⟨s.regs.rdi, 24⟩
def stateRegion (s : Cpu) (extent : Nat) : Region := ⟨s.regs.rsi, extent⟩
def stackRegion (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩

structure Entry (base : Val) (s : Cpu) (extent : Nat) : Prop where
  pc : s.rip = sitePC base 0
  imageLoaded : ImageLoaded base s.mem
  live : s.ms = none
  codePC : ∀ i : Site, canonical (sitePC base i) = true
  canReturn : canonical (returnAddress s) = true
  returnOutside : ∀ i : Site, returnAddress s ≠ sitePC base i
  descriptorAligned : s.regs.rdi.toNat % 8 = 0
  stateAligned : s.regs.rsi.toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  descriptorFit : (descriptorRegion s).Valid
  stateFit : (stateRegion s extent).Valid
  stackFit : (stackRegion s).Valid
  descriptorSeparate : (descriptorRegion s).Disjoint (stateRegion s extent)
  distinct : s.regs.rdi ≠ s.regs.rsi
  matchExtent : (descriptor s).extent.toNat = extent
  codeSeparate : valid (descriptor s) = true → Separated base (destination s) (descriptor s).count.toNat
  stackSeparate : (stackRegion s).Disjoint (stateRegion s extent)

def bytes (m : Mem) : Zero.Memory :=
  fun a => UInt8.ofBitVec (m.read (BitVec.ofNat 64 a))

def expected (s : Cpu) : Nat × Zero.Memory :=
  reference (bytes s.mem) s.regs.rsi.toNat (descriptor s).toJob

def trace (s : Cpu) : List Observation := logEvents (callSites (descriptor s)) s

def Serial (base : Val) (s t : Cpu) : Prop :=
  Observed base (returnAddress s) (callSites (descriptor s)) (trace s) s t

def Result (s t : Cpu) : Prop :=
  t.regs.rax.toNat = (expected s).1 ∧ Shadow t.mem (expected s).2

def ABI (s t : Cpu) : Prop :=
  t.rip = returnAddress s ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
  Saves s t ∧ ambient t = ambient s

def Contains (r : Region) (a : Nat) : Prop :=
  r.base.toNat ≤ a ∧ a < r.base.toNat + r.size

def InBounds (s : Cpu) (extent : Nat) (a : Access) : Prop :=
  ∀ i < a.2.2, let p := a.2.1.toNat + i
    p < 2^64 ∧ if a.1 then Contains (stateRegion s extent) p
      else Contains (descriptorRegion s) p ∨ Contains (stackRegion s) p

def PeerBytes (initial : Zero.Memory) (writes : List Peer) : Zero.Memory :=
  writes.foldl (fun m w a => if a = w.1.toNat then UInt8.ofBitVec w.2 else m a) initial

def ReferenceClaim : Prop :=
  ∀ base s extent, Entry base s extent → ∃ t, Serial base s t ∧ Result s t ∧
    (valid (descriptor s) = false → t.mem = s.mem)

def ABIClaim : Prop :=
  ∀ base s extent, Entry base s extent → ∃ t, Serial base s t ∧ ABI s t

def MemoryClaim : Prop :=
  ∀ base s extent, Entry base s extent → ∃ t, Serial base s t ∧
    (∀ a ∈ (trace s).flatMap Observation.data, InBounds s extent a) ∧
    (∀ a < 2^64, ¬ Contains (stateRegion s extent) a → bytes t.mem a = bytes s.mem a)

def TerminationClaim : Prop :=
  ∀ base s extent, Entry base s extent → ∃ t, Serial base s t ∧
    BeforeReturn base (returnAddress s) (callSites (descriptor s)).length s t ∧
    t.rip = returnAddress s ∧ (trace s).length ≤ 18 + 6 * (descriptor s).count.toNat

def ConcurrencyClaim : Prop :=
  ∀ base s extent, Entry base s extent →
    ∀ slots : List (List Peer), slots.length = (trace s).length + 1 →
      (∀ w ∈ slots.flatten, SparesImage base w ∧ ∀ e ∈ trace s, Spares w e) →
      ∃ t, Scheduled base (returnAddress s) slots (callSites (descriptor s)) (trace s) s t ∧ ABI s t ∧
        t.regs.rax.toNat = (expected s).1 ∧ Shadow t.mem (PeerBytes (expected s).2 slots.flatten)

def PublicTraceClaim : Prop :=
  ∀ base s t n m, Entry base s n → Entry base t m →
    descriptor s = descriptor t → s.regs.rdi = t.regs.rdi →
    s.regs.rsi = t.regs.rsi → s.regs.rsp = t.regs.rsp → trace s = trace t

def DisclosureClaim : Prop :=
  ∀ base s extent, Entry base s extent → ∃ t, Serial base s t ∧ Result s t ∧ ambient t = ambient s

def timingSafe (inst : Instr) : Bool :=
  match inst.op with
  | .mov .. | .bin .. | .un .. | .jcc .. | .jmp .. | .ret => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧ TerminationClaim

def EffectsClaim : Prop :=
  ∀ base s extent, Entry base s extent → ∃ t, Serial base s t ∧ ABI s t ∧
    (∀ a < 2^64, ¬ Contains (stateRegion s extent) a → bytes t.mem a = bytes s.mem a)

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

end Libp2p.Zero.X86_64
