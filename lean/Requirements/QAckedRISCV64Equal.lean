import Requirements.QAckedRISCV64
import Requirements.QStreamOfRISCV64Equal

namespace Libp2p.QAcked.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Handle.RISCV64 (Machine)
open QStreamOf.RISCV64 (Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable [placement : Placement] {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 48}


def CanChange (c : Call) (p : Mapping) (a : Address) : Prop :=
  ∃ b, Writable c b ∧ ∃ k < 8, a = p.physical b + BitVec.ofNat 64 k

def Granted (c : Call) (ev : Observation) : Prop :=
  ∀ wr a n, ev.data = some (wr,a,n) →
    if wr then n = 8 ∧ Writable c a else Readable c a n

def ABI (c : Call) (p : Mapping) (s t : Machine) (saved : Fin 13 → Address) : Prop :=
  Stable p s t ∧ t.regs.get? .PC = some c.stop ∧ t.regs.get? .x2 = some c.stack ∧
  t.regs.get? .x10 = some (0#64) ∧ regsKnown t saved

def Result (c : Call) (p : Mapping) (s t : Machine) (saved : Fin 13 → Address) : Prop :=
  t.regs.get? .x10 = some (0#64) ∧ t.mem = (referenceState c p s saved).mem

def ReferenceClaim : Prop := ∀ c p s saved, Entry c p s saved →
  ∃ t, Run c s (trace c) t ∧ Result c p s t saved
def ABIClaim : Prop := ∀ c p s saved, Entry c p s saved →
  ∃ t, Run c s (trace c) t ∧ ABI c p s t saved
def MemoryClaim : Prop := ∀ c p s saved, Entry c p s saved →
  ∃ t, Run c s (trace c) t ∧ RAMFrame p.ordinary s t ∧
    (∀ a, ¬ CanChange c p a → t.mem[a.toNat]? = s.mem[a.toNat]?) ∧
    ∀ ev ∈ trace c, Granted c ev
def TerminationClaim : Prop := ∀ c p s saved, Entry c p s saved →
  ∃ t, Run c s (trace c) t ∧ t.regs.get? .PC = some c.stop ∧ (trace c).length ≤ 72
def ConcurrencyClaim : Prop := ∀ c p s saved, Entry c p s saved →
  ∀ groups : List (List (Address × BitVec 8)), groups.length = (trace c).length + 1 →
    (∀ w ∈ groups.flatten, PeerSafe c p w.1) →
    ∃ t, Run c s (trace c) t ∧ ABI c p s t saved ∧ Result c p s t saved ∧
      Interleaves c p s (trace c) groups (applyPeerWrites t groups.flatten)
def PublicTraceClaim : Prop := ∀ c p q s t x y, Entry c p s x → Entry c q t y →
  ∃ u v, Run c s (trace c) u ∧ Run c t (trace c) v
def DisclosureClaim : Prop := ∀ c p s saved, Entry c p s saved →
  ∃ t, Run c s (trace c) t ∧ Result c p s t saved ∧ ABI c p s t saved
def timingSafe : instruction → Bool
  | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8)
  | .RTYPE (_,_,_,.ADD) | .RTYPE (_,_,_,.SUB) | .RTYPE (_,_,_,.SLTU)
  | .RTYPE (_,_,_,.AND) | .BTYPE (_,_,_,.BEQ) | .ITYPE (_,_,_,.ADDI)
  | .JAL _ | .JALR _ => true
  | _ => false
def TimingClaim : Prop := sites.all (fun site => timingSafe site.scalar) = true ∧
  QStreamOf.RISCV64.sites.all (fun site => QStreamOf.RISCV64.timingSafe site.scalar) = true ∧
  TerminationClaim
def EffectsClaim : Prop := ∀ c p s saved, Entry c p s saved →
  ∃ t, Run c s (trace c) t ∧ Preserved s t ∧ RAMFrame p.ordinary s t

def placedRequirements : Requirements where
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

def PlacementClaim : Prop := ∀ q : Placement, Equal (@placedRequirements q)
abbrev fixedPlacement : Placement := ⟨-2048,by decide +kernel⟩
def requirements := @placedRequirements fixedPlacement

end Libp2p.QAcked.RISCV64
