import Requirements.KeepOutboundARM64Access
import Models.VarintLengthARM64
import Proofs.Baseline

namespace Libp2p.KeepOutbound.ARM64
open Arm64
open Reference.KeepOutbound
open ListOutbound.ARM64 (Span)
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

open VarintLength.ARM64 (ambient applyStateWrites)
abbrev PeerWrite := Address × BitVec 8

def PeerSafe (event : Access) (a : Address) : Prop :=
  ¬ Span event.1 4 a ∧ ∀ d, event.2 = some d → ¬ Span d.address d.size a

inductive Interleaves (base : Address) : State → List Access → List (List PeerWrite) → State → Prop where
  | done (s : State) (tail : List PeerWrite) : Interleaves base s [] [tail] (applyStateWrites s tail)
  | cpu {s after final : State} {e : Access} {trace : List Access}
      {batch : List PeerWrite} {slots : List (List PeerWrite)} :
      Retires base [e] (applyStateWrites s batch) after → Interleaves base after trace slots final →
      Interleaves base s (e :: trace) (batch :: slots) final

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ | .ldr .W64 .X64 false _ _ | .str .X64 _ _
  | .ldr .W32 .W32 false _ _ | .str .W32 _ _
  | .logicalShift .W64 .ORR _ _ _ .LSL 0 | .cbz .W64 _ _ _
  | .condSelect .W64 .CSEL _ _ _ .CC | .bCond .CS _ | .b _
  | .addSubShift .W64 _ _ _ _ .LSL 0 | .addSubImm .W64 _ _ _ _ false
  | .logicalImm .W64 .AND _ _ 1 | .dataProc3 .W64 .MADD _ _ _ _
  | .moveWide .W64 .MOVZ _ _ 0 | .bl _ | .ret .lr => true
  | _ => false

def ReferenceClaim : Prop := ∀ c s, Entry c s →
  ∃ tr t, Retires c.base tr s t ∧ t.readReg64 .x0 = 0 ∧
    Contents c t.mem (adjust c.input) ∧ (adjust c.input).Perm c.input.peers

def ABIClaim : Prop := ∀ c s, Entry c s →
  ∃ tr t, Retires c.base tr s t ∧ t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status ∧
    t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) ∧
    (∀ i < 10, t.readReg64 (.gpr (BitVec.ofNat 5 (19+i))) = s.readReg64 (.gpr (BitVec.ofNat 5 (19+i)))) ∧
    t.readReg64 .x29 = s.readReg64 .x29 ∧ t.readReg64 .lr = s.readReg64 .lr ∧ ambient t = ambient s

def MemoryClaim : Prop := ∀ c s, Entry c s →
  ∃ tr t, Retires c.base tr s t ∧ Safe c tr ∧ Outside c s.mem t.mem ∧ Permissions s.mem t.mem

def TerminationClaim : Prop := ∀ c s, Entry c s →
  ∃ tr t, Retires c.base tr s t ∧ t.pc = s.readReg64 .lr ∧
    (∀ ev ∈ tr, ev.1 ≠ s.readReg64 .lr) ∧
    ∀ tr' u, Retires c.base tr' s u → u.pc = s.readReg64 .lr →
      (∀ ev ∈ tr', ev.1 ≠ s.readReg64 .lr) → u = t ∧ tr' = tr

def ConcurrencyClaim : Prop := ∀ c s, Entry c s →
  ∃ tr t, Retires c.base tr s t ∧ Contents c t.mem (adjust c.input) ∧
    ∀ slots : List (List PeerWrite), slots.length = tr.length+1 →
      (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true ∧ ∀ ev ∈ tr, PeerSafe ev w.1) →
      Interleaves c.base s tr slots (applyStateWrites t slots.flatten)

def PublicTraceClaim : Prop := ∀ c, ∃ tr, ∀ s, Entry c s →
  ∃ t, Retires c.base tr s t ∧ t.pc = s.readReg64 .lr

def DisclosureClaim : Prop := ∀ c s, Entry c s →
  ∃ tr t, Retires c.base tr s t ∧ t.readReg64 .x0 = 0 ∧ Contents c t.mem (adjust c.input) ∧
    Outside c s.mem t.mem ∧ ambient t = ambient s

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ListOutbound.ARM64.instructions.all timingSafe = true ∧
  ∀ c s, Entry c s → ∃ tr t, Retires c.base tr s t ∧ t.pc = s.readReg64 .lr ∧
    tr.length ≤ 64 * (c.input.peers.length + prefixSize c.input) + 55

def EffectsClaim : Prop := ∀ c s, Entry c s →
  ∃ tr t, Retires c.base tr s t ∧ t.trace = s.trace ∧ ambient t = ambient s

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.KeepOutbound.ARM64
