import Models.ShellDropRISCV64Close
namespace Libp2p.ShellDrop.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open ShellConnEvent
open Libp2p.VarintLength.RISCV64 (applyPeerWrites)

def Segment (base stop : Address) (safe : Address → Prop) (s : Machine)
    (trace : List Observation) (t : Machine) :=
  ClosedExecution base stop safe s trace t ∧
    ∀ slots : List (List (Address × BitVec 8)), slots.length = trace.length + 1 →
      (∀ w ∈ slots.flatten, safe w.1) →
        Interleaves base stop safe s trace (applyPeerWrites t slots.flatten)

abbrev Post := Placement → Machine → Address → Address → Address → Request → Machine → Nat → Prop

def Results (post : Post) : Prop :=
  ∀ p s base state query err stop q l, Boundary p s base state query err stop q l →
    let safe := PeerSafe p base state query err stop q
    if Fits q then
      released l q = [l.socket] ∧ remaining l q = none ∧
      ∃ u, Segment base stop safe s (before base state query err q) u ∧ CloseReady base l u ∧
        ∀ v, Reply p base u v →
          ∃ t, Segment base stop safe v (after base) t ∧
            post p s state query stop q t ((before base state query err q).length + 1 + (after base).length)
    else
      released l q = [] ∧ remaining l q = some l ∧
        ∃ t, Segment base stop safe s (denied base state) t ∧
          post p s state query stop q t (denied base state).length

def ReferenceClaim := Results (fun p s state query _ q t _ =>
  t.regs.get? .x10 = some (status q) ∧ t.mem = (expected p s state query q).mem)

def ABIClaim := Results (fun p s _ _ stop _ t _ =>
  t.regs.get? .PC = some stop ∧ Stable p s t)

def MemoryClaim := Results (fun p s state query _ q t _ =>
  t.mem = (expected p s state query q).mem ∧ RAMFrame p.ordinary s t)

def TerminationClaim := Results (fun _ _ _ _ _ _ _ n => n ≤ 27)

def EffectsClaim := Results (fun p s state query stop q t _ =>
  Stable p s t ∧ t.regs.get? .PC = some stop ∧
  t.regs.get? .x10 = some (status q) ∧ t.mem = (expected p s state query q).mem)

def PublicTraceClaim : Prop :=
  ∀ base state query err q r, SameLayout q r →
    (Fits q ↔ Fits r) ∧ before base state query err q = before base state query err r

def timingSafe (instruction : instruction) : Bool :=
  match instruction with
  | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8) | .BTYPE (_,_,_,.BLTU)
  | .RTYPE (_,_,_,.SUB) | .RTYPE (_,_,_,.ADD)
  | .ECALL () | .ITYPE (_,_,_,.ADDI) | .JALR (0, .Regidx 1, .Regidx 0) => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := image.map UInt8.ofBitVec
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := ReferenceClaim ∧ MemoryClaim
  timing := sites.all (fun s => timingSafe s.scalar) = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ShellDrop.RISCV64
