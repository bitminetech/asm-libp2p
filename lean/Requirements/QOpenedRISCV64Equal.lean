import Models.QOpenedRISCV64Contract

noncomputable section
namespace Libp2p.QOpened.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

def Permitted (c : Call) (os : List Observation) :=
  ∀ o ∈ os, ∀ a n, o.data = some (a,n) → c.allowed a n

def timingSafe : instruction → Bool
  | .LOAD _ | .STORE _ | .ITYPE (_, _, _, .ADDI) | .RTYPE (_, _, _, .ADD)
  | .MUL _ | .JALR _ | .ITYPE (_,_,_,.ANDI) | .JAL (_, .Regidx 0) | .JAL (_, .Regidx 1) | .BTYPE (_,_,_,.BEQ)
  | .SHIFTIOP (_,_,_,.SRLI) | .BTYPE (_,_,_,.BNE) => true
  | _ => false


local instance reqPlacement : Stream.RISCV64.Placement := streamPlacement
local instance reqResetPlacement : QReset.RISCV64.Placement := qResetPlacement


def Safe (c : Call) : Block → Prop
  | .code os => Permitted c os
  | .lookup => ∀ p s t, Piece c p s t .lookup →
      ∀ e ∈ Stream.RISCV64.trace c.lookup p s, ∀ a width, (e.exposed c.lookup).data = some (a, width) →
        width = 8 ∧ (c.lookup.readable a ∨ c.lookup.frameWord a ∨ a = c.lookup.output)
  | .cancel => StreamAbort.RISCV64.Safe c.cancel
  | .resolve => ∀ event ∈ QConnOf.RISCV64.trace c.resolve, ∀ writes address width,
      event.data = some (writes, address, width) →
      ∀ i < width, QConnOf.RISCV64.InOwned c.resolve (address + BitVec.ofNat 64 i)
  | .create => StreamNew.RISCV64.Safe c.create
  | .reject => ∀ e ∈ QReset.RISCV64.trace c.reject, ∀ write a n, e.data = some (write, a, n) →
      ∀ i < n, QReset.RISCV64.Accessible c.reject (a + BitVec.ofNat 64 i)
  | .bind => ∀ event ∈ QStreamBind.RISCV64.callTrace c.bind, ∀ direction address size,
      event.data = some (direction, address, size) →
      (direction = false ∧ QStreamBind.RISCV64.Readable c.bind address size) ∨
        QStreamBind.RISCV64.Writable c.bind direction address size

def Bounded (c : Call) : Block → Prop
  | .code xs => xs.length ≤ 80
  | .lookup => ∀ p s t, Piece c p s t .lookup → (Stream.RISCV64.trace c.lookup p s).length ≤ 50
  | .cancel => (StreamAbort.RISCV64.events c.cancel).length ≤ 53 + 942*c.q.abort.reset.nodes.length
  | .resolve => (QConnOf.RISCV64.trace c.resolve).length ≤ 27
  | .create => StreamNew.RISCV64.cost c.create ≤ 1350 + 11*c.q.create.table.heads.length
  | .reject => (QReset.RISCV64.trace c.reject).length ≤ 39
  | .bind => (QStreamBind.RISCV64.callTrace c.bind).length ≤ 21

def PublicTraceClaim : Prop := ∀ c p s t,
  Boundary c p s → Boundary c p t →
  ∃ x y, Run c p s x ∧ Run c p t y ∧
    (∀ a b x y, Piece c p a x .lookup → Piece c p b y .lookup →
      Stream.RISCV64.trace c.lookup p a = Stream.RISCV64.trace c.lookup p b) ∧
    StreamAbort.RISCV64.requirements.publicTrace ∧
    QConnOf.RISCV64.requirements.publicTrace ∧
    StreamNew.RISCV64.requirements.publicTrace ∧
    QReset.RISCV64.requirements.publicTrace ∧
    QStreamBind.RISCV64.requirements.publicTrace

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s →
    ∃ t, Run c p s t ∧ post c p s t

def ReferenceClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ Correct c.q ∧ Matches c p s t)
def ABIClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller)
def MemoryClaim : Prop :=
  Results (fun c p s t => Footprint c p s t ∧ (∀ k ∈ route c, Safe c k) ∧
    Discv5.Baseline.Equal Stream.RISCV64.requirements ∧
    Discv5.Baseline.Equal StreamAbort.RISCV64.requirements ∧
    Discv5.Baseline.Equal QConnOf.RISCV64.requirements ∧
    Discv5.Baseline.Equal StreamNew.RISCV64.requirements ∧
    Discv5.Baseline.Equal QReset.RISCV64.requirements ∧
    Discv5.Baseline.Equal QStreamBind.RISCV64.requirements)
def TerminationClaim : Prop :=
  Results (fun c p s t => (route c).length ≤ 20 ∧ (∀ k ∈ route c, Bounded c k) ∧ ∀ u, Run c p s u → u = t)
def DisclosureClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ Matches c p s t)
def EffectsClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧ Matches c p s t)

def requirements : Discv5.Baseline.Requirements where
  image := image.map UInt8.ofBitVec
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := sites.all (fun s => timingSafe s.scalar) = true ∧
    Stream.RISCV64.requirements.timing ∧
    StreamAbort.RISCV64.requirements.timing ∧
    QConnOf.RISCV64.requirements.timing ∧
    StreamNew.RISCV64.requirements.timing ∧
    QReset.RISCV64.requirements.timing ∧
    QStreamBind.RISCV64.requirements.timing ∧
    PublicTraceClaim
  effects := EffectsClaim

end Libp2p.QOpened.RISCV64
