import Requirements.QCloseRISCV64

namespace Libp2p.QClose.RISCV64

open LeanRV64D
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (applyPeerWrites)

abbrev AcrossEntries (claim : Call → Mapping → Machine → Prop) :=
  ∀ c p s, Entry c p s → claim c p s

def Run (c : Call) (s t : Machine) : Prop := Retires c (trace c) s t

def InOwned (c : Call) (write : Bool) (a : Address) : Prop :=
  c.frame.Contains a ∨ if write then c.request.fits ∧ c.state.Contains a
    else c.state.Contains a ∨ c.arg.Contains a

def WriteAllowed (c : Call) (p : Mapping) (a : Address) : Prop :=
  ∃ base, c.writable base ∧ ∃ i < 8, a = p.physical base + BitVec.ofNat 64 i

def ReferenceClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c s final ∧ final.regs.get? .x10 = some (QClose.status c.request) ∧
    final.mem = (result c p s).mem

def ABIClaim : Prop := AcrossEntries fun c _ s =>
  ∃ final, Run c s final ∧ final.regs.get? .PC = some c.returnPC ∧
    final.regs.get? .x2 = some c.stack ∧ final.regs.get? .x1 = some c.returnPC ∧
    ∀ r, volatile r = false → final.regs.get? r = s.regs.get? r

def MemoryClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c s final ∧ final.mem = (result c p s).mem ∧ RAMFrame p.ordinary s final ∧
    (∀ event ∈ trace c, ∀ write address width, event.data = some (write, address, width) →
      ∀ i < width, InOwned c write (address + BitVec.ofNat 64 i)) ∧
    (∀ a, ¬ WriteAllowed c p a → final.mem[a.toNat]? = s.mem[a.toNat]?)

def TerminationClaim : Prop := AcrossEntries fun c _ s =>
  ∃ final, Run c s final ∧ final.regs.get? .PC = some c.returnPC ∧
    (∀ event ∈ trace c, event.pc ≠ c.returnPC) ∧
    (∀ other, Run c s other → other = final)

def ConcurrencyClaim : Prop := AcrossEntries fun c p s =>
  ∀ slots : List (List Peer), slots.length = (trace c).length + 1 →
    (∀ w ∈ slots.flatten, PeerSafe c p w.1) →
    ∃ serial, Run c s serial ∧ serial.mem = (result c p s).mem ∧
      let final := applyPeerWrites serial slots.flatten
      Interleaves c s (trace c) slots final ∧
      final.regs.get? .PC = some c.returnPC ∧ final.regs.get? .x10 = some (QClose.status c.request)

structure PublicSame (c d : Call) : Prop where
  base : c.base = d.base
  events : c.events = d.events
  input : c.input = d.input
  stack : c.stack = d.stack
  header : c.request.header = d.request.header

def PublicTraceClaim : Prop := ∀ c d p q s t, Entry c p s → Entry d q t → PublicSame c d →
  ∃ sf tf, Run c s sf ∧ Run d t tf ∧ trace c = trace d

def DisclosureClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c s final ∧ final.mem = (result c p s).mem ∧
    final.regs.get? .x10 = some (QClose.status c.request) ∧
    (∀ r, volatile r = false → final.regs.get? r = s.regs.get? r)

def timingSafe : instruction → Bool
  | .LOAD (_, _, _, false, 8) | .STORE (_, _, _, 8) | .ITYPE (_, _, _, .ADDI) |
    .RTYPE (_, _, _, .ADD) | .BTYPE (_, _, _, .BNE) | .JAL (_, .Regidx 1) |
    .JALR (0, .Regidx 1, .Regidx 0) => true
  | _ => false

def TimingClaim : Prop := sites.all (fun s => timingSafe s.scalar) = true ∧
  QEvent.RISCV64.sites.all (fun s => QEvent.RISCV64.timingSafe s.scalar) = true ∧
  AcrossEntries fun c _ s => ∃ final, Run c s final ∧
    (trace c).length = if c.request.fits then 39 else 25

def EffectsClaim : Prop := AcrossEntries fun c _ s =>
  ∃ final, Run c s final ∧ final.tags = s.tags ∧ final.sailOutput = s.sailOutput ∧
    final.cycleCount = s.cycleCount ∧ final.choiceState = s.choiceState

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

end Libp2p.QClose.RISCV64
