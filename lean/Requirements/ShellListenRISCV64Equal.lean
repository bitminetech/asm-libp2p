import Models.ShellListenRISCV64Report
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def Outcomes (extra : Args → Prop) :=
  ∀ p s base q stop, Boundary p s base q stop → Linked p s base q →
    Executed p s base q stop ∧ extra q

def Callees := Equal ShellAddress.RISCV64.requirements ∧ Equal ShellSockaddr.RISCV64.requirements

def ReferenceClaim := Outcomes (fun q => ∀ d, Effects .linux q.request d)
def ABIClaim := Outcomes (fun q => q.frame.toNat % 16 = 0)
def MemoryClaim := Outcomes (fun q => ∀ d, Bounded .linux q.request d)
def TerminationClaim := Outcomes (fun q => OptionBound q.request)
def EffectsClaim := Outcomes (fun q => ∀ d, Effects .linux q.request d)
def PublicTraceClaim := Outcomes (fun q => Schedule q.request)

def timingSafe (instruction : instruction) : Bool :=
  match instruction with
  | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8) | .BTYPE (_,_,_,.BNE)
  | .BTYPE (_,_,_,.BLTU) | .UTYPE (_,_,.LUI) | .RTYPE (_,_,_,.SUB)
  | .BTYPE (_,_,_,.BGEU) | .SHIFTIOP (3,_,_,.SLLI) | .BTYPE (_,_,_,.BLT) | .BTYPE (_,_,_,.BEQ) | .JAL (_, .Regidx 0) | .JAL (_, .Regidx 1) | .ECALL () | .RTYPE (_,_,_,.ADD)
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

end Libp2p.ShellListen.RISCV64
