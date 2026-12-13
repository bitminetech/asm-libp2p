import Requirements.BehaviourPenaltyRISCV64Execution
import Proofs.Baseline

namespace Libp2p.BehaviourPenalty.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites)

def counterBytes (c : Call) (p : Placement) (s : Machine) (value : Word) : Prop :=
  ∀ i < 8, (p.view s).byteAt (addressAt c.counter i) = (value >>> (8 * i)).setWidth 8

def memoryFootprint (c : Call) (p : Placement) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ i < 8, a ≠ addressAt (p.physical c.counter) i) →
    t.mem[a.toNat]? = s.mem[a.toNat]?

structure Run (c : Call) (p : Placement) (s : Machine) (events : List TraceEvent)
    (t : Machine) : Prop where
  retires : Closed c p s events t
  footprint : byteTraffic events = bufferTraffic c

def ReferenceClaim : Prop := ∀ c p s, Entry c p s →
  ∃ events t, Run c p s events t ∧
    TailResult c p s t (reference c p s).1 (raisedFlags (reference c p s).2) ∧
    counterBytes c p t (reference c p s).1

def ABIClaim : Prop := ∀ c p s, Entry c p s →
  ∃ events t, Run c p s events t ∧ t.regs.get? .PC = some c.back ∧ t.regs.get? .x10 = some 0 ∧
    ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r

def MemoryClaim : Prop := ∀ c p s, Entry c p s →
  ∃ events t, Run c p s events t ∧ memoryFootprint c p s t ∧ counterBytes c p t (reference c p s).1

def TerminationClaim : Prop := ∀ c p s, Entry c p s →
  ∃ events t, Run c p s events t ∧ events.length ≤ 617 ∧
    t.regs.get? .PC = some c.back ∧ ∀ e ∈ events, e.pc ≠ c.back

def ConcurrencyClaim : Prop := ∀ c p s, Entry c p s →
  ∃ events t, Run c p s events t ∧
    ∀ (slots : List (List (Address × BitVec 8))), slots.length = events.length + 1 →
      (∀ w ∈ slots.flatten, PeerSafe c p w.1) →
      Interleaves c p s events (applyPeerWrites t slots.flatten) ∧
      counterBytes c p (applyPeerWrites t slots.flatten) (reference c p s).1

/-- The two numeric arguments and the address layout are public at this scoring boundary. -/
def PublicTraceClaim : Prop := ∀ c p q s t, Entry c p s → Entry c q t →
  mappedBytes (p.view s) c.counter 8 = mappedBytes (q.view t) c.counter 8 →
  mappedBytes (p.view s) c.count 8 = mappedBytes (q.view t) c.count 8 →
  ∃ events u v, Run c p s events u ∧ Run c q t events v

def DisclosureClaim : Prop := ∀ c p s, Entry c p s →
  ∃ events t, Run c p s events t ∧ memoryFootprint c p s t ∧
    TailResult c p s t (reference c p s).1 (raisedFlags (reference c p s).2) ∧
    (reference c p s).2.overflow = false ∧ (reference c p s).2.underflow = false ∧
    (reference c p s).2.denormalOperand = false

/-- Profile with unit retire costs for fixed-latency integer, memory and fflags operations.
    The remainder of the observation is the checked fetch and data-access trace. -/
def timingSafe : instruction → Bool
  | .RTYPE (_, _, _, op) => match op with
    | .ADD | .SUB | .SLL | .SLT | .SLTU | .XOR | .SRL | .SRA | .OR | .AND => true
  | .ITYPE _ | .SHIFTIOP _ | .UTYPE _ | .BTYPE _ | .JAL _ | .JALR _ | .LOAD _ | .STORE _ => true
  | .CSRReg (csr, _, rd, .CSRRS) => (csr == 1#12) && (rd == LeanRV64D.Functions.zreg)
  | _ => false

def TimingClaim : Prop := scalarSites.length = 110 ∧ image.length = 342 ∧
  scalarSites.all (fun site => timingSafe site.scalar) = true ∧ TerminationClaim ∧ PublicTraceClaim

def EffectsClaim : Prop := ∀ c p s, Entry c p s →
  ∃ events t, Run c p s events t ∧ t.tags = s.tags ∧ t.sailOutput = s.sailOutput ∧
    t.cycleCount = s.cycleCount ∧ t.choiceState = s.choiceState

def requirements : Discv5.Baseline.Requirements where
  image := image.map (fun b => UInt8.ofNat b.toNat)
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.BehaviourPenalty.RISCV64
