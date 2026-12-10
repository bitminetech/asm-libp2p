import Requirements.Observed
import Proofs.ObservedRISCV64Output

namespace Libp2p.Observed.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintPut.RISCV64 (PeerSafe applyPeerWrites)

def Path (p : Placement) (s : Libp2p.VarintPut.RISCV64.Machine) (address selector : Address) : List Site :=
  callPath (mappedBytes (p.view s) address 8) (mappedBytes (p.view s) selector 8)

def Run (p : Placement) (base address selector ret : Address) (s final : Libp2p.VarintPut.RISCV64.Machine) : Prop :=
  FirstReturn base ret s (Path p s address selector) final

def Output (p : Placement) (s final : Libp2p.VarintPut.RISCV64.Machine) (address selector out : Address) : Prop :=
  ArgumentReg.x10.read final = some 0 ∧ bufferBytes p final out = referenceOutput p s address selector

def ReferenceClaim : Prop := ReferenceBridge ∧
  ∀ p s base address selector out ret, Entry p s base address selector out ret →
    ∃ final, Run p base address selector ret s final ∧ Output p s final address selector out

def ABIClaim : Prop := ∀ p s base address selector out ret, Entry p s base address selector out ret →
  ∃ final, Run p base address selector ret s final ∧ final.regs.get? .PC = some ret ∧ Kept s final

def MemoryClaim : Prop := ∀ p s base address selector out ret, Entry p s base address selector out ret →
  ∃ final, Run p base address selector ret s final ∧ Frame p (outputRegion out) s final

def TerminationClaim : Prop := ∀ p s base address selector out ret, Entry p s base address selector out ret →
  ∃ final, Run p base address selector ret s final ∧
    (Path p s address selector).length ≤ 135 ∧ final.regs.get? .PC = some ret

def ConcurrencyClaim : Prop := ∀ p s base address selector out ret, Entry p s base address selector out ret →
  ∀ (slots : List (List (Address × BitVec 8))), slots.length = (Path p s address selector).length + 1 →
    PeerWrites (PeerSafe p base (inputRegions address selector) (outputRegion out)) slots.flatten →
    ∃ serial final, Run p base address selector ret s serial ∧
      Interleaves base ret (PeerSafe p base (inputRegions address selector) (outputRegion out))
        s (Path p s address selector) final ∧
      final = applyPeerWrites serial slots.flatten ∧ final.regs.get? .PC = some ret ∧
      Output p s final address selector out

def DataPath (p : Placement) (s : Libp2p.VarintPut.RISCV64.Machine) (address selector out : Address) :
    List DataAccess :=
  callAccesses address selector out (mappedBytes (p.view s) address 8) (mappedBytes (p.view s) selector 8)

def PublicTraceClaim : Prop := ∀ p s t base address selector out ret,
  Entry p s base address selector out ret → Entry p t base address selector out ret →
  mappedBytes (p.view s) address 8 = mappedBytes (p.view t) address 8 →
  mappedBytes (p.view s) selector 8 = mappedBytes (p.view t) selector 8 →
  ∃ sf tf, Run p base address selector ret s sf ∧ Run p base address selector ret t tf ∧
    AccessReplay base s (Path p s address selector) (DataPath p s address selector out) sf ∧
    AccessReplay base t (Path p t address selector) (DataPath p t address selector out) tf ∧
    Path p s address selector = Path p t address selector ∧
    DataPath p s address selector out = DataPath p t address selector out

def DisclosureClaim : Prop := ∀ p s base address selector out ret, Entry p s base address selector out ret →
  ∃ final, Run p base address selector ret s final ∧ Output p s final address selector out ∧ Kept s final

def timingSafe (site : Site) : Bool :=
  match site.instr with
  | .LOAD .. | .STORE .. | .ITYPE .. | .RTYPE .. | .BTYPE .. | .JAL ..
  | .C_MV .. | .C_SD .. | .C_LD .. | .C_LI .. | .C_ADDI .. | .C_BNEZ .. | .C_BEQZ ..
  | .C_J .. | .C_SRLI .. | .C_SUB .. | .C_JR .. | .SHIFTIOP .. => true
  | _ => false

def TimingClaim : Prop := sites.all timingSafe = true ∧ TerminationClaim

def EffectsClaim : Prop := ∀ p s base address selector out ret, Entry p s base address selector out ret →
  ∃ final, Run p base address selector ret s final ∧ final.sailOutput = s.sailOutput

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.Observed.RISCV64
