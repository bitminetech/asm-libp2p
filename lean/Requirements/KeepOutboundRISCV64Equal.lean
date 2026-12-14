import Requirements.KeepOutboundRISCV64Access
import Requirements.ListOutboundRISCV64Equal

namespace Libp2p.KeepOutbound.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Reference.KeepOutbound
open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 83}


def ABI (c : Call) (p : Mapping) (s t : Machine) (saved : Fin 13 → Address) : Prop :=
  Stable p s t ∧ t.regs.get? .PC = some c.stop ∧ t.regs.get? .x2 = some c.stack ∧
  t.regs.get? .x10 = some (0#64) ∧ regsKnown t saved

def Result (c : Call) (p : Mapping) (t : Machine) : Prop :=
  t.regs.get? .x10 = some (0#64) ∧ Contents c p t (adjust c.input) ∧
    (adjust c.input).Perm c.input.peers

def ReferenceClaim : Prop := ∀ c p s saved, Entry c p s saved →
  ∃ tr t, Run c s tr t ∧ Result c p t
def ABIClaim : Prop := ∀ c p s saved, Entry c p s saved →
  ∃ tr t, Run c s tr t ∧ ABI c p s t saved
def MemoryClaim : Prop := ∀ c p s saved, Entry c p s saved →
  ∃ tr t, Run c s tr t ∧ RAMFrame p.ordinary s t ∧ Outside c p s t ∧ ∀ ev ∈ tr, Permitted c ev
def TerminationClaim : Prop := ∀ c p s saved, Entry c p s saved →
  ∃ tr t, Run c s tr t ∧ t.regs.get? .PC = some c.stop ∧
    tr.length ≤ 64 * (c.input.peers.length + prefixSize c.input) + 71 ∧
    ∀ other u, Run c s other u → u = t ∧ other.length = tr.length
def ConcurrencyClaim : Prop := ∀ c p s saved, Entry c p s saved →
  ∃ tr t, Run c s tr t ∧ ABI c p s t saved ∧ Result c p t ∧
    ∀ groups : List (List (Address × BitVec 8)), groups.length = tr.length + 1 →
      (∀ w ∈ groups.flatten, PeerSafe c p w.1) →
      Interleaves c p s tr groups (applyPeerWrites t groups.flatten)
def PublicTraceClaim : Prop := ∀ c, ∃ tr, ∀ p s saved, Entry c p s saved → ∃ t, Run c s tr t
def DisclosureClaim : Prop := ∀ c p s saved, Entry c p s saved →
  ∃ tr t, Run c s tr t ∧ Result c p t ∧ ABI c p s t saved ∧ Outside c p s t
def timingSafe : instruction → Bool
  | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8) | .LOAD (_,_,_,true,4) | .STORE (_,_,_,4)
  | .RTYPE (_,_,_,.ADD) | .ITYPE (_,_,_,.ADDI) | .SHIFTIOP (_,_,_,.SLLI)
  | .BTYPE (_,_,_,.BEQ) | .BTYPE (_,_,_,.BNE) | .BTYPE (_,_,_,.BLTU) | .BTYPE (_,_,_,.BGEU)
  | .JAL _ | .JALR _ => true
  | _ => false
def TimingClaim : Prop := sites.all (fun site => timingSafe site.scalar) = true ∧
  ListOutbound.RISCV64.sites.all (fun site => ListOutbound.RISCV64.timingSafe site.scalar) = true ∧
  TerminationClaim
def EffectsClaim : Prop := ∀ c p s saved, Entry c p s saved →
  ∃ tr t, Run c s tr t ∧ Preserved s t ∧ RAMFrame p.ordinary s t

def requirements : Requirements where
  image := image.map UInt8.ofBitVec
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.KeepOutbound.RISCV64
