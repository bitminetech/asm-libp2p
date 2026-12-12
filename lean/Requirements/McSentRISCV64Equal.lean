import Models.McSentRISCV64Schedule
import Proofs.Baseline

namespace Libp2p.McSent.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord applyPeerWrites)

structure Entry (c : Call) (p : Placement) (s : Machine) : Prop where
  boundary : CallBoundary c p s
  loaded : ImageMapped (p.view s) c.base
  returnExecutable : p.executable c.stop
  pc : s.regs.get? .PC = some (sitePC c.base 0)
  stateArg : s.regs.get? .x10 = some c.data.entry
  stackAligned : ∃ sp : Address, s.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  link : s.regs.get? .x1 = some c.stop

abbrev AcrossEntries (claim : Call → Placement → Machine → Prop) :=
  ∀ c p s, Entry c p s → claim c p s

def trace (c : Call) : List Observation := callTrace c.base c.data

def Run (c : Call) (s final : Machine) : Prop :=
  FirstReturn c.base c.stop s (trace c) final

def InOwned (c : Call) (a : Address) : Prop :=
  (∃ i < c.bytes, a = c.data.entry + BitVec.ofNat 64 i) ∨
  (∃ i < 16, a = c.data.query + BitVec.ofNat 64 i) ∨
  (∃ i < 8, a = c.data.output + BitVec.ofNat 64 i)

def WritablePhysical (c : Call) (p : Placement) (a : Address) : Prop :=
  (∃ i < 8, a = p.physical c.data.output + BitVec.ofNat 64 i) ∨
  (c.data.sends ∧ ∃ i < 8, a = p.physical c.data.slot + BitVec.ofNat 64 i)

def ReferenceClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c s final ∧ final.regs.get? .x10 = some 0#64 ∧ final.mem = (c.data.reference p.physical s).mem

def ABIClaim : Prop := AcrossEntries fun c _ s =>
  ∃ final, Run c s final ∧ final.regs.get? .PC = some c.stop ∧
    ∀ register, volatile register = false → final.regs.get? register = s.regs.get? register

def MemoryClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c s final ∧ final.mem = (c.data.reference p.physical s).mem ∧ RAMFrame p.ordinary s final ∧
    (∀ event ∈ trace c, ∀ writes address width, event.data = some (writes, address, width) →
      ∀ i < width, InOwned c (address + BitVec.ofNat 64 i)) ∧
    (∀ a, ¬ WritablePhysical c p a → final.mem[a.toNat]? = s.mem[a.toNat]?)

def TerminationClaim : Prop := AcrossEntries fun c _ s =>
  ∃ final, Run c s final ∧ final.regs.get? .PC = some c.stop ∧
    ∀ other observations, FirstReturn c.base c.stop s observations other →
      other = final ∧ observations = trace c

def ConcurrencyClaim : Prop := AcrossEntries fun c p s =>
  ∀ slots : List (List (Address × BitVec 8)),
    slots.length = (trace c).length + 1 →
    (∀ w ∈ slots.flatten, PeerSafe c p w.1) →
    ∃ serial, Run c s serial ∧ serial.mem = (c.data.reference p.physical s).mem ∧
      let final := applyPeerWrites serial slots.flatten
      Interleaves c.base c.stop (PeerSafe c p) s (trace c) final ∧
      final.regs.get? .PC = some c.stop ∧ final.regs.get? .x10 = some 0#64

structure PublicSame (c d : Call) : Prop where
  base : c.base = d.base
  state : c.data.entry = d.data.entry
  input : c.data.query = d.data.query
  output : c.data.output = d.data.output
  peer : c.data.peer = d.data.peer
  clampBranch : (c.data.config.toNat < 3) ↔ (d.data.config.toNat < 3)
  verdict : c.data.sends ↔ d.data.sends

def PublicTraceClaim : Prop := ∀ c d p q s t,
  Entry c p s → Entry d q t → PublicSame c d →
  ∃ sf tf, Run c s sf ∧ Run d t tf ∧ trace c = trace d

def DisclosureClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c s final ∧ final.regs.get? .x10 = some 0#64 ∧
    final.mem = (c.data.reference p.physical s).mem ∧ Kept s final

/-- Scalar architectural timing accounts for retired instructions and public
fetch/load/store addresses. Physical operand latency is platform-dependent. -/
def timingSafe : instruction → Bool
  | .LOAD _ | .STORE (_, _, _, 8) | .STORE (_, _, _, 4)
  | .RTYPE (_, _, _, .ADD) | .RTYPE (_, _, _, .SRL) | .RTYPE (_, _, _, .SLL)
  | .SHIFTIOP (5, _, _, .SRLI) | .SHIFTIOP (1, _, _, .SLLI) | .SHIFTIOP (3, _, _, .SLLI)
  | .BTYPE (_, _, _, .BGEU) | .BTYPE (_, _, _, .BLTU)
  | .ITYPE (_, _, _, .ADDI) | .ITYPE (_, _, _, .ANDI) | .JALR _ => true
  | _ => false

def TimingClaim : Prop := sites.all (fun site => timingSafe site.scalar) = true ∧
  AcrossEntries fun c _ s => ∃ final, Run c s final ∧
    (trace c).length = 19 + (if c.data.config.toNat < 3 then 0 else 1) + (if c.data.sends then 5 else 0)

def EffectsClaim : Prop := AcrossEntries fun c _ s =>
  ∃ final, Run c s final ∧ final.tags = s.tags ∧
    final.sailOutput = s.sailOutput ∧ final.cycleCount = s.cycleCount ∧ final.choiceState = s.choiceState

def requirements : Requirements where
  image := image.map (UInt8.ofNat ∘ BitVec.toNat)
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.McSent.RISCV64
