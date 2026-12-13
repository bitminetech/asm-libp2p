import Models.NoiseOutRISCV64Schedule
import Proofs.Baseline

namespace Libp2p.NoiseOut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord applyPeerWrites)

structure Entry (c : Call) (p : Placement) (s : Machine) : Prop where
  boundary : Boundary c p s
  loaded : ImageMapped (p.view s) c.base
  returnExecutable : p.executable c.stop

abbrev AcrossEntries (claim : Call → Placement → Machine → Prop) :=
  ∀ c p s, Entry c p s → claim c p s

def trace (c : Call) : List Observation := callTrace c

def Run (c : Call) (s final : Machine) : Prop :=
  FirstReturn c.base c.stop s (trace c) final

def InOwned (c : Call) (a : Address) : Prop :=
  ∃ buffer ∈ c.args, ∃ i < buffer.2, a = atByte buffer.1 i

def WritablePhysical (c : Call) (p : Placement) (a : Address) : Prop :=
  ∃ address, Writable c address ∧ ∃ i < 8, a = p.physical address + BitVec.ofNat 64 i

def statusWord (c : Call) : Address :=
  if c.request.toNat ≤ capacity - c.used.toNat then 0 else 1

def ReferenceClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c s final ∧ final.regs.get? .x10 = some (statusWord c) ∧ final.mem = (resultState c p s).mem ∧
    (statusWord c = 1 → final.mem = s.mem)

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
      final.regs.get? .PC = some c.stop ∧ final.regs.get? .x10 = some (statusWord c)

structure PublicSame (c d : Call) : Prop where
  base : c.base = d.base
  input : c.input = d.input
  output : c.output = d.output
  connection : c.connection = d.connection
  used : c.used = d.used
  request : c.request = d.request
  transport : c.transport = d.transport

def PublicTraceClaim : Prop := ∀ c d p q s t,
  Entry c p s → Entry d q t → PublicSame c d →
  ∃ sf tf, Run c s sf ∧ Run d t tf ∧ trace c = trace d

def DisclosureClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c s final ∧ final.regs.get? .x10 = some (statusWord c) ∧
    final.mem = (resultState c p s).mem ∧ Kept s final

/-- Scalar architectural timing accounts for retired instructions and public
fetch/load/store addresses. Physical operand latency is platform-dependent. -/
def timingSafe : instruction → Bool
  | .LOAD _ | .STORE (_, _, _, 8)
  | .BTYPE (_, _, _, .BNE) | .BTYPE (_, _, _, .BLTU)
  | .RTYPE (_, _, _, .ADD) | .RTYPE (_, _, _, .SUB)
  | .ITYPE (_, _, _, .ADDI) | .ITYPE (_, _, _, .ANDI) | .JALR _ => true
  | _ => false

def TimingClaim : Prop := sites.all (fun site => timingSafe site.scalar) = true ∧
  AcrossEntries fun c _ s => ∃ final, Run c s final ∧
    (trace c).length = (if statusWord c = 1 then 7 else if c.transport then 13 else 14)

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

end Libp2p.NoiseOut.RISCV64
