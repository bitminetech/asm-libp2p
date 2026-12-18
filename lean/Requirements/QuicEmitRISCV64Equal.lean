import Requirements.QuicEmitRISCV64ABI
noncomputable section
namespace Libp2p.QuicEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)

attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement

def timingSafe : instruction → Bool
  | .LOAD _ | .STORE _ | .ITYPE (_, _, _, .ADDI) | .RTYPE (_, _, _, .ADD)
  | .JALR _ | .ITYPE (_,_,_,.ANDI) | .JAL (_, .Regidx 0) | .JAL (_, .Regidx 1) | .BTYPE (_,_,_,.BEQ)
  | .ITYPE (_,_,_,.ORI) | .UTYPE (_,_,.LUI) | .RTYPE (_,_,_,.SUB)
  | .BTYPE (_,_,_,.BNE) | .BTYPE (_,_,_,.BGEU) => true
  | _ => false


def Within (base stack input output : Word) (q : Request) (a : Word) :=
  (∃ k, Fits q k ∧ a = base+word k) ∨
  (∃ j, j%8 = 0 ∧ j+8 ≤ 144 ∧ a = stack+word j) ∨
  a = input ∨ a = input+8 ∨ a = output

def SiteSafe (base stack input output : Word) (q : Request) (o : Observation) :=
  ∀ a n, o.data = some (a,n) → n = 8 ∧ Within base stack input output q a

def Safe (c : Call) (e : Edge) :=
  ∀ o ∈ traceAt c.base c.state c.frame c.request c.actions c.q e,
    SiteSafe c.state c.frame c.request c.actions c.q o

def ChildBound (v : Invocation) : Prop :=
  match v.job with
  | .reset t => (QReset.RISCV64.trace (qresetCall v t)).length ≤ 64
  | .reserve t => (QEvent.RISCV64.trace (qeventCall v t)).length ≤ 64
  | .handle => (StreamHandle.RISCV64.trace (stream_handleCall v)).length ≤ 64
  | .room _ => (ShellRoom.RISCV64.publicTrace (qroomBase v.base) (v.buffers.events v.q) v.buffers.args).length ≤ 64
  | .consume res t => (ChunkTake.RISCV64.events (chunk_takeCall v res t)).length ≤ 980 + 8*(ChunkTake.count t).toNat

def Bounded (c : Call) (p : Mapping) (e : Edge) :=
  (traceAt c.base c.state c.frame c.request c.actions c.q e).length ≤ 28 ∧
  ∀ j, e.job c.q = some j → ∀ x y,
    Child p (c.instanceAt e j) x y →
    ChildBound (c.instanceAt e j)


/-- The Sail trace and every child trace are functions of the public call,
independent of the placement of RAM, stack contents and payload bytes. -/
def PublicTraceClaim : Prop :=
  QReset.RISCV64.requirements.publicTrace ∧
  QEvent.RISCV64.requirements.publicTrace ∧
  StreamHandle.RISCV64.requirements.publicTrace ∧
  QRoom.RISCV64.requirements.publicTrace ∧
  ChunkTake.RISCV64.requirements.publicTrace ∧
  ∀ c p p' s t,
  Boundary c p s → Boundary c p' t →
  ∃ x y, Run c p s x ∧ Run c p' t y ∧
    ∀ e ∈ route c.q c.initial, ∀ j, e.job c.q = some j → ∀ l m u v,
      Child p (c.instanceAt e j) l m → Child p' (c.instanceAt e j) u v →
      Loaded p (c.instanceAt e j) l ∧ Loaded p' (c.instanceAt e j) u ∧
      CallRun p (c.instanceAt e j) l m ∧ CallRun p' (c.instanceAt e j) u v

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s → ∃ t, Run c p s t ∧ post c p s t

def ReferenceClaim := Results (fun c p s t =>
  t.regs.get? .x10 = some 0 ∧ Agree p c.scratch (outcome c p s) t ∧ (∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?))
def ABIClaim := Results (fun c p s t => Preserved c p s t)
def MemoryClaim := Results (fun c p s t => (∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?) ∧
  (∀ e ∈ route c.q c.initial, Safe c e) ∧
  Discv5.Baseline.Equal QReset.RISCV64.requirements ∧
  Discv5.Baseline.Equal QEvent.RISCV64.requirements ∧
  Discv5.Baseline.Equal StreamHandle.RISCV64.requirements ∧
  Discv5.Baseline.Equal QRoom.RISCV64.requirements ∧
  Discv5.Baseline.Equal ChunkTake.RISCV64.requirements)
def TerminationClaim := Results (fun c p s t =>
  (route c.q c.initial).length ≤ budget c.initial ∧
  (∀ e ∈ route c.q c.initial, Bounded c p e) ∧
  ∀ u, Run c p s u → u = t)
def EffectsClaim := Results (fun c p s t => Preserved c p s t ∧ (∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?))

def requirements : Discv5.Baseline.Requirements where
  image := image.map UInt8.ofBitVec
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  disclosure := ReferenceClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  timing := sites.all (fun x => timingSafe x.scalar) = true ∧
    QReset.RISCV64.requirements.timing ∧
    QEvent.RISCV64.requirements.timing ∧
    StreamHandle.RISCV64.requirements.timing ∧
    QRoom.RISCV64.requirements.timing ∧
    ChunkTake.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.QuicEmit.RISCV64
