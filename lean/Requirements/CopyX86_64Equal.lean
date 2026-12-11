import Proofs.Baseline
import Models.CopyX86_64Contract

namespace Libp2p.Copy.X86_64

open X86
open Libp2p.VarintPut.X86_64 (Observation)

structure Entry (base : Val) (s : Cpu) (sourceExtent stateExtent : Nat) : Prop where
  pc : s.rip = sitePC base 0
  imageLoaded : ImageLoaded base s.mem
  live : s.ms = none
  codePC : ∀ i : Site, canonical (sitePC base i) = true
  canReturn : canonical (returnAddress s) = true
  returnOutside : ∀ i : Site, returnAddress s ≠ sitePC base i
  descriptorAligned : s.regs.rdi.toNat % 8 = 0
  descriptorFit : s.regs.rdi.toNat + 48 < 2^64
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackFit : s.regs.rsp.toNat + 8 < 2^64
  pointersDistinct : s.regs.rsi ≠ s.regs.rdx
  emptySourceSeparate : sourceExtent = 0 → ¬Within s.regs.rdx.toNat stateExtent s.regs.rsi.toNat
  sourceMatch : (readJob s).sourceExtent.toNat = sourceExtent
  stateMatch : (readJob s).stateExtent.toNat = stateExtent
  layout : Layout (readJob s).toJob s.regs.rsi.toNat s.regs.rdx.toNat
  codeSeparate : ∀ i < image.length,
    ¬Within s.regs.rdx.toNat stateExtent (base + BitVec.ofNat 64 i).toNat
  stackSeparate : ∀ i < 8,
    ¬Within s.regs.rdx.toNat stateExtent (s.regs.rsp + BitVec.ofNat 64 i).toNat
  descriptorSeparate : ∀ i < 48,
    ¬Within s.regs.rdx.toNat stateExtent (s.regs.rdi + BitVec.ofNat 64 i).toNat

def Readable (s : Cpu) (sourceExtent stateExtent : Nat) (a : Val) : Prop :=
  Region s.regs.rdi 48 a ∨ Region s.regs.rsp 8 a ∨
    if (readJob s).mode = 0#64 then Region s.regs.rsi sourceExtent a
    else Region s.regs.rdx stateExtent a

def Trace (s : Cpu) : List Observation := logEvents (callSites s) s

def Serial (base : Val) (s t : Cpu) : Prop :=
  Observed base (returnAddress s) (callSites s) (Trace s) s t

def Result (s t : Cpu) : Prop :=
  t.regs.rax = BitVec.ofNat 64 (expected s).1 ∧ Shadow t.mem (expected s).2

def ABI (s t : Cpu) : Prop :=
  t.rip = returnAddress s ∧ t.ms = none ∧ ABIFrame s t

def Capacity (j : WordJob) : Prop :=
  j.destinationOffset.toNat + j.count.toNat ≤ j.stateExtent.toNat ∧
    j.sourceOffset.toNat + j.count.toNat ≤
      (if j.mode = 0 then j.sourceExtent else j.stateExtent).toNat

def ReferenceClaim : Prop :=
  ∀ base s src dst, Entry base s src dst → ∃ t, Serial base s t ∧ Result s t ∧
    ((expected s).1 ≠ 0 → t.mem = s.mem) ∧ (Capacity (readJob s) → (expected s).1 ≠ 1)

def ABIClaim : Prop :=
  ∀ base s src dst, Entry base s src dst → ∃ t, Serial base s t ∧ ABI s t

def MemoryClaim : Prop :=
  ∀ base s src dst, Entry base s src dst → ∃ t, Serial base s t ∧
    (∀ a ∈ (Trace s).map Observation.access, AccessWithin (Readable s src dst) (Region s.regs.rdx dst) a) ∧
    (∀ p, ¬Region s.regs.rdx dst p → t.mem.read p = s.mem.read p)

def TerminationClaim : Prop :=
  ∀ base s src dst, Entry base s src dst → ∃ t, Serial base s t ∧
    BeforeReturn base (returnAddress s) (callSites s).length s t ∧ t.rip = returnAddress s ∧
    (Trace s).length ≤ 38 + 8 * (readJob s).count.toNat

def peerBytes (writes : List Peer) : List PeerWrite :=
  writes.map fun w => (w.1.toNat, UInt8.ofBitVec w.2)

def ConcurrencyClaim : Prop :=
  ∀ base s src dst, Entry base s src dst →
    ∀ slots : List (List Peer), slots.length = (Trace s).length + 1 →
      (∀ w ∈ slots.flatten, SparesImage base w ∧ ∀ e ∈ Trace s, Spares w e) →
      (∀ sr ds count, (callPlan s).2 = some (sr, ds, count) →
        Away sr.toNat ds.toNat count.toNat (peerBytes slots.flatten)) →
      ∃ t, Scheduled base (returnAddress s) slots (callSites s) (Trace s) s t ∧ ABI s t ∧
        t.regs.rax = BitVec.ofNat 64 (expected s).1 ∧
        Shadow t.mem (applyWrites (peerBytes slots.flatten) (expected s).2)

def PublicTraceClaim : Prop :=
  ∀ base s t src dst src' dst', Entry base s src dst → Entry base t src' dst' →
    readJob s = readJob t → s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi →
    s.regs.rdx = t.regs.rdx → s.regs.rsp = t.regs.rsp →
    ∃ a b, Serial base s a ∧ Serial base t b ∧ Trace s = Trace t

def DisclosureClaim : Prop :=
  ∀ base s src dst, Entry base s src dst → ∃ t, Serial base s t ∧ Result s t ∧ ABIFrame s t

def timingSafe (inst : Instr) : Bool :=
  match inst.op with
  | .mov .. | .bin .. | .un .. | .jcc .. | .jmp .. | .ret => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧ TerminationClaim

def EffectsClaim : Prop :=
  ∀ base s src dst, Entry base s src dst → ∃ t, Serial base s t ∧ ABI s t ∧
    (∀ p, ¬Region s.regs.rdx dst p → t.mem.read p = s.mem.read p)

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

end Libp2p.Copy.X86_64
