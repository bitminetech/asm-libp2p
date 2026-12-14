import Models.MuxRstRISCV64Schedule
import Proofs.Baseline

namespace Libp2p.MuxRst.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord applyPeerWrites)

structure Entry (c : Call) (p : Placement) (s : Machine) : Prop where
  boundary : Boundary c p s
  loaded : ImageMapped (p.view s) c.base
  returnExecutable : p.executable c.stop
  pc : s.regs.get? .PC = some (sitePC c.base 0)
  distinct : ∀ i < queueBytes, ∀ j < queueBytes,
    p.physical (c.state + BitVec.ofNat 64 i) = p.physical (c.state + BitVec.ofNat 64 j) → i = j
  writable : ∀ i < queueBytes, p.writable (c.state + BitVec.ofNat 64 i)
  stackAligned : ∃ sp : Address, s.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  link : s.regs.get? .x1 = some c.stop

abbrev AcrossEntries (claim : Call → Placement → Machine → Prop) :=
  ∀ c p s, Entry c p s → claim c p s

def trace (c : Call) : List Observation := (path c).map (expectedEvent c)

def Run (c : Call) (s final : Machine) : Prop :=
  FirstReturn c.base c.stop s (trace c) final

def InOwned (c : Call) (a : Address) : Prop :=
  (∃ i < queueBytes, a = c.state + BitVec.ofNat 64 i) ∨
  (∃ i < inputBytes, a = c.input + BitVec.ofNat 64 i)

def WritablePhysical (c : Call) (p : Placement) (a : Address) : Prop :=
  hasRoom c.count = true ∧
    ((∃ i < 8, a = p.physical c.state + BitVec.ofNat 64 i) ∨
     (∃ i < 4, a = p.physical c.slotAddress + BitVec.ofNat 64 i))

def ReferenceClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c s final ∧ final.regs.get? .x10 = some 0#64 ∧ final.mem = (resultState c p s).mem

def ABIClaim : Prop := AcrossEntries fun c _ s =>
  ∃ final, Run c s final ∧ final.regs.get? .PC = some c.stop ∧
    ∀ register, volatile register = false → final.regs.get? register = s.regs.get? register

def MemoryClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c s final ∧ final.mem = (resultState c p s).mem ∧ RAMFrame p.ordinary s final ∧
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
    ∃ serial, Run c s serial ∧ serial.mem = (resultState c p s).mem ∧
      let final := applyPeerWrites serial slots.flatten
      Interleaves c.base c.stop (PeerSafe c p) s (trace c) final ∧
      final.regs.get? .PC = some c.stop ∧ final.regs.get? .x10 = some 0#64

structure PublicSame (c d : Call) : Prop where
  base : c.base = d.base
  state : c.state = d.state
  input : c.input = d.input
  count : c.count = d.count

def PublicTraceClaim : Prop := ∀ c d p q s t,
  Entry c p s → Entry d q t → PublicSame c d →
  ∃ sf tf, Run c s sf ∧ Run d t tf ∧ trace c = trace d

def DisclosureClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c s final ∧ final.regs.get? .x10 = some 0#64 ∧
    final.mem = (resultState c p s).mem ∧ Kept s final

/-- Scalar architectural timing accounts for retired instructions and public
fetch/load/store addresses. Physical operand latency is platform-dependent. -/
def timingSafe : instruction → Bool
  | .LOAD (_, _, _, false, 8) | .LOAD (_, _, _, true, 4)
  | .STORE (_, _, _, 8) | .STORE (_, _, _, 4)
  | .RTYPE (_, _, _, .ADD) | .SHIFTIOP (_, _, _, .SLLI)
  | .BTYPE (_, _, _, .BGEU) | .ITYPE (_, _, _, .ADDI) | .JALR _ => true
  | _ => false

def TimingClaim : Prop := sites.all (fun site => timingSafe site.scalar) = true ∧
  AcrossEntries fun c _ s => ∃ final, Run c s final ∧
    (trace c).length ≤ 12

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

end Libp2p.MuxRst.RISCV64
