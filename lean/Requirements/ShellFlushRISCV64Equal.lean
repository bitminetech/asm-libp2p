import Models.ShellFlushRISCV64Report
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open ShellConnEvent (Fits Valid)

def Executed (p : Placement) (s : Machine) (base : Word) (q : Args) (stop : Address) (send : Service) :=
  let r := reference q.request q.used send
  let out := fun t => Preserved p s q stop t ∧ Output p s q r t ∧ Frame p s q t
  launch p s base q stop send out (report p base q stop r out)

def Outcomes (extra : Placement → Machine → Args → Service → Prop) :=
  ∀ p s base q stop send, Boundary p s base q stop → Linked p s base q →
    Permitted 11 q.used send →
      Executed p s base q stop send ∧ extra p s q send

def Callees := Equal ShellMove.RISCV64.requirements ∧
  Equal ShellConnEvent.RISCV64.requirements ∧ Equal ShellDrop.RISCV64.requirements

def ReferenceClaim := Outcomes (fun _ _ q send =>
  (reference q.request q.used send).sent = ((plan q.request q.used send).map credited).sum)

def ABIClaim := Outcomes (fun _ _ q _ => q.frame.toNat % 16 = 0)
def MemoryClaim := Outcomes (fun _ _ q send =>
  ∀ ev ∈ completions q.request (reference q.request q.used send), Valid ev ∧ Fits ev)

def TerminationClaim := Outcomes (fun _ _ q send =>
  (plan q.request q.used send).length ≤ q.used ∧
    (reference q.request q.used send).sent ≤ q.used ∧ q.used ≤ 1073741824)

def EffectsClaim := Outcomes (fun p s q send =>
  let r := reference q.request q.used send
  q.used ≠ 0 → q.request.room < 64 →
    r = ⟨1,0,0⟩ ∧ plan q.request q.used send = [] ∧
    finish (ShellDrop.RISCV64.store p) (fun _ _ => s) q.ctx q.events q.request q.used r s = s ∧
    completions q.request r = [] ∧ released q.lease r = [])

/-- The reported send lengths and OS replies are public. Payload contents
    do not select the trace, the move size, or the event descriptors. -/
def PublicTraceClaim := Outcomes (fun _ _ q send =>
  ∀ q' : Args, q'.used = q.used → q'.request.room = q.request.room →
    plan q'.request q'.used send = plan q.request q.used send ∧
    reference q'.request q'.used send = reference q.request q.used send)

def timingSafe (instruction : instruction) : Bool :=
  match instruction with
  | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8) | .BTYPE (_,_,_,.BNE)
  | .BTYPE (_,_,_,.BLTU) | .UTYPE (_,_,.LUI) | .RTYPE (_,_,_,.SUB)
  | .BTYPE (_,_,_,.BEQ) | .JAL (_, .Regidx 0) | .JAL (_, .Regidx 1) | .ECALL () | .RTYPE (_,_,_,.ADD)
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

end Libp2p.ShellFlush.RISCV64
