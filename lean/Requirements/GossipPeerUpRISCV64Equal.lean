import Models.GossipPeerUpRISCV64Contract

noncomputable section
namespace Libp2p.GossipPeerUp.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

def Permitted (c : Call) (os : List Observation) :=
  ∀ o ∈ os, ∀ a n, o.data = some (a,n) → c.allowed a n

def timingSafe : instruction → Bool
  | .LOAD _ | .STORE _ | .ITYPE (_, _, _, .ADDI) | .RTYPE (_, _, _, .ADD)
  | .MUL _ | .JALR _ | .JAL (_, .Regidx 1) | .BTYPE (_,_,_,.BEQ) => true
  | _ => false

def jobOf (c : Call) : Zero.WordJob := ⟨word (bytes c.q),0,word (bytes c.q)⟩

def Safe (c : Call) : Block → Prop
  | .code os => Permitted c os
  | .lookup => ∀ event ∈ DwRing.RISCV64.trace c.lookup, ∀ addr, event.data = some addr →
      addr.2 = 8 ∧ (DwRing.RISCV64.Readable c.lookup addr.1 ∨ addr.1 = c.lookup.output)
  | .wipe => ∀ a ∈ Zero.RISCV64.callAccess (jobOf c) c.jobPtr c.dst,
      Copy.RISCV64.AccessWithin [⟨c.jobPtr,24⟩] ⟨c.dst,bytes c.q⟩ a
  | .attempt => ∀ k ∈ StreamOpen.RISCV64.route c.attempt, StreamOpen.RISCV64.Safe c.attempt k
  | .resolve => ∀ event ∈ StreamIndex.RISCV64.trace c.resolve, ∀ addr, event.data = some addr →
      addr.2 = 8 ∧ (StreamIndex.RISCV64.Readable c.resolve addr.1 ∨ addr.1 = c.resolve.output)

def cost (c : Call) : Block → Nat
  | .code xs => xs.length
  | .lookup => (DwRing.RISCV64.trace c.lookup).length
  | .wipe => (Zero.RISCV64.callSites (jobOf c)).length
  | .attempt => ((StreamOpen.RISCV64.route c.attempt).map (StreamOpen.RISCV64.cost c.attempt)).sum
  | .resolve => (StreamIndex.RISCV64.trace c.resolve).length

def budget (c : Call) : Block → Nat
  | .code xs => xs.length
  | .lookup => DwRing.RISCV64.path.length
  | .wipe => 15 + 5 * bytes c.q
  | .attempt => ((StreamOpen.RISCV64.route c.attempt).map (StreamOpen.RISCV64.budget c.attempt)).sum
  | .resolve => StreamIndex.RISCV64.path.length

def Matches (c : Call) (p : Mapping) (s t : Machine) := t.mem = (result c p s).mem
def changeBytes (c : Call) (payload : List Byte) :=
  {c with q := {c.q with stream := (StreamOpen.RISCV64.changeBytes c.attempt payload).q}}

def PublicTraceClaim : Prop := ∀ c p s t payload,
  Boundary c p s → Boundary (changeBytes c payload) p t → c.q.stream.offer.bytes.length = payload.length →
  let d := changeBytes c payload
  ∃ x y, Run c p s x ∧ Run d p t y ∧ route c = route d ∧
    DwRing.RISCV64.trace c.lookup = DwRing.RISCV64.trace d.lookup ∧
    Zero.RISCV64.callSites (jobOf c) = Zero.RISCV64.callSites (jobOf d) ∧
    Zero.RISCV64.callAccess (jobOf c) c.jobPtr c.dst = Zero.RISCV64.callAccess (jobOf d) d.jobPtr d.dst ∧
    StreamIndex.RISCV64.trace c.resolve = StreamIndex.RISCV64.trace d.resolve ∧
    StreamOpen.RISCV64.route c.attempt = StreamOpen.RISCV64.route d.attempt ∧
    StreamNew.RISCV64.stages c.attempt.alloc = StreamNew.RISCV64.stages d.attempt.alloc ∧
    StreamNew.RISCV64.lookupTrace c.attempt.alloc = StreamNew.RISCV64.lookupTrace d.attempt.alloc ∧
    StreamMsOut.RISCV64.events c.attempt.greet = StreamMsOut.RISCV64.events d.attempt.greet ∧
    (.offer ∈ StreamOpen.RISCV64.route c.attempt → StreamPropose.RISCV64.events c.attempt.offer = StreamPropose.RISCV64.events d.attempt.offer) ∧
    c.attempt.dispose = d.attempt.dispose ∧ c.attempt.drop = d.attempt.drop

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s →
    ∃ t, Run c p s t ∧ post c p s t

def ReferenceClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ Correct c.q ∧ Matches c p s t)
def ABIClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller)
def MemoryClaim : Prop :=
  Results (fun c p s t => Footprint c p s t ∧ (∀ k ∈ route c, Safe c k) ∧
    Discv5.Baseline.Equal DwRing.RISCV64.requirements ∧
    Discv5.Baseline.Equal Zero.RISCV64.requirements ∧
    Discv5.Baseline.Equal StreamOpen.RISCV64.requirements ∧
    Discv5.Baseline.Equal StreamIndex.RISCV64.requirements)
def TerminationClaim : Prop :=
  Results (fun c p s t => ((route c).map (cost c)).sum ≤ ((route c).map (budget c)).sum ∧ ∀ u, Run c p s u → u = t)
def DisclosureClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ Matches c p s t)
def EffectsClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧ Matches c p s t)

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
    DwRing.RISCV64.requirements.timing ∧
    Zero.RISCV64.requirements.timing ∧
    StreamOpen.RISCV64.requirements.timing ∧
    StreamIndex.RISCV64.requirements.timing ∧
    PublicTraceClaim
  effects := EffectsClaim

end Libp2p.GossipPeerUp.RISCV64
