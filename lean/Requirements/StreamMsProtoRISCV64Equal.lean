import Requirements.IdxDelRISCV64Equal
import Models.StreamMsProtoRISCV64Schedule
import Requirements.GSAllocRISCV64Equal

noncomputable section
namespace Libp2p.StreamMsProto.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

def Allowed (c : Call) (o : Observation) : Prop :=
  ∀ a n, o.data = some (a,n) → c.readable a n ∨ (n = 8 ∧ c.writable a)
def Good (c : Call) (xs : List Observation) : Prop := ∀ o ∈ xs, Allowed c o
def EncoderSafe (c : Call) :=
  ∀ o ∈ encodeTrace c, ∀ a n, o.data = some (a,n) →
    (MsProtoPut.RISCV64.Borrowed c.q.slice (c.frame+32) (c.entry+8) a n ∧
      (Span ⟨c.frame+32,16⟩ a n ∨ Span ⟨c.entry+8,c.q.slice.span⟩ a n)) ∨
    (((a = c.buf ∧ n = 8) ∨ (MsProtoPut.RISCV64.OutByte c.buf a ∧ n = 1)) ∧ Span ⟨c.buf,144⟩ a n)
def Safe (c : Call) :=
  Good c (firstTrace c) ∧ EncoderSafe c ∧ Good c (middleTrace c) ∧
  StreamQueue.RISCV64.Safe c.queue ∧ Good c (endTrace c)
def timingSafe (i : instruction) :=
  StreamQueue.RISCV64.timingSafe i || MsProtoPut.RISCV64.timingSafe i

def PublicTraceClaim : Prop := ∀ c p s t bytes, Boundary c p s →
  let d := {c with q := {c.q with bytes := bytes}}
  Boundary d p t → c.q.bytes.length = bytes.length →
  ∃ a b, Run c s a ∧ Run d t b ∧ events c = events d

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s →
    ∃ t, Run c s t ∧ post c p s t

def ReferenceClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some (status c.q) ∧ Correct c.q ∧ t.mem = (result c p s).mem)
def ABIClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧ t.regs.get? .x1 = some c.caller)
def MemoryClaim : Prop :=
  Results (fun c p s t => Footprint c p s t ∧ Safe c)
def TerminationClaim : Prop :=
  Results (fun c _p s t => steps c ≤ 2700 + 7*c.q.bytes.length + 6*c.q.frame.length ∧ ∀ u, Run c s u → u = t)
def DisclosureClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some (status c.q) ∧ t.mem = (result c p s).mem)
def EffectsClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧ t.regs.get? .x1 = some c.caller ∧ t.mem = (result c p s).mem)

def requirements : Discv5.Baseline.Requirements where
  image := image.map UInt8.ofBitVec
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := sites.all (fun s => timingSafe s.scalar) = true ∧
    MsProtoPut.RISCV64.requirements.timing ∧ StreamQueue.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.StreamMsProto.RISCV64
