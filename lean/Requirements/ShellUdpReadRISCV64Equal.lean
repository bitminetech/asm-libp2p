import Models.ShellUdpReadRISCV64Cycle
namespace Libp2p.ShellUdpRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


def Outcomes (extra : Placement → Machine → Args → Service → Prop) :=
  ∀ p s base q stop read, Boundary p s base q stop → Linked p s base q → Permitted read →
    Executed p s base q stop read ∧ extra p s q read

def Callees := Equal ShellAddress.RISCV64.requirements

def ReferenceClaim := Outcomes (fun _ _ q read =>
  Plan .linux read q.request (reference .linux q.request read))
def ABIClaim := Outcomes (fun _ _ q _ => q.frame.toNat % 16 = 0)
def MemoryClaim := Outcomes (fun _ _ q read => Footprint q.request (reference .linux q.request read))
def TerminationClaim := Outcomes (fun _ _ q read =>
  attempts (reference .linux q.request read) ≤ q.request.room / 64)
def EffectsClaim := Outcomes (fun _ _ q read =>
  q.request.room < 2112 → reference .linux q.request read = .full)

/-- Only reply lengths and sender fields affect the public receive schedule. -/
def PublicTraceClaim := Outcomes (fun _ _ q read =>
  ∀ other : Service, (∀ c, (read c).shape = (other c).shape) →
    schedule (reference .linux q.request read) = schedule (reference .linux q.request other))

def timingSafe (instruction : instruction) : Bool :=
  match instruction with
  | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8) | .BTYPE (_,_,_,.BNE)
  | .BTYPE (_,_,_,.BLTU) | .UTYPE (_,_,.LUI) | .RTYPE (_,_,_,.SUB)
  | .SHIFTIOP (_,_,_,.SLLI) | .ITYPE (_,_,_,.ANDI)
   | .JAL (_, .Regidx 0) | .JAL (_, .Regidx 1) | .ECALL () | .RTYPE (_,_,_,.ADD)
  | .ITYPE (_,_,_,.ADDI) | .JALR (0, .Regidx 1, .Regidx 0) => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := image.map UInt8.ofBitVec
  reference := ReferenceClaim ∧ Callees
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := ReferenceClaim ∧ MemoryClaim
  timing := sites.all (fun s => timingSafe s.scalar) = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ShellUdpRead.RISCV64
