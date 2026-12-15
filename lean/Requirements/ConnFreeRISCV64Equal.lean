import Models.ConnFreeRISCV64Contract
import Requirements.HeapFreeRISCV64Equal

noncomputable section
namespace Libp2p.ConnFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

def before (c : Call) :=
  [event c.base 0,event c.base 1 (some (c.frame,8)),event c.base 2 (some (c.input,8)),
   event c.base 3,event c.base 4 (some (c.record+128,8)),event c.base 5 (some (c.record+128,8)),
   event c.base 6 (some (c.record+4,4)),event c.base 7 (some (c.state+1584,8)),
   event c.base 8,event c.base 9 (some (c.state+1584,8)),event c.base 10 (some (c.slot,8)),
   event c.base 11,event c.base 12]
def afterCall (c : Call) := [event c.base 13 (some (c.frame,8)), event c.base 14,event c.base 15]
def events (c : Call) := before c ++ HeapFree.RISCV64.events c.leaf ++ afterCall c

def Run (c : Call) (p : Mapping) (s t : Machine) :=
  ∃ u v, Segment c.base c.caller s (before c) u ∧ HeapFree.RISCV64.Boundary c.leaf p u ∧
    HeapFree.RISCV64.Run c.leaf u v ∧ Segment c.base c.caller v (afterCall c) t

def Safe (c : Call) : Prop :=
  (∀ o ∈ before c ++ afterCall c, ∀ a n, o.data = some (a,n) →
    c.readable a n ∨ (a = c.record+4 ∧ n = 4)) ∧ HeapFree.RISCV64.Safe c.leaf

def timingSafe (instruction : instruction) : Bool :=
  match instruction with
  | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8) | .STORE (_,_,_,4) | .RTYPE (_,_,_,.ADD)
  | .ITYPE (_,_,_,.ADDI) | .JAL (_, .Regidx 1) | .JALR (0, .Regidx 1, .Regidx 0) => true
  | _ => false

def PublicTraceClaim : Prop := ∀ c p s t, Boundary c p s → Boundary c p t →
  ∃ a b, Run c p s a ∧ Run c p t b ∧
    ∀ u v, Run c p s u → Run c p t v → u.regs.get? .x10 = v.regs.get? .x10

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s →
    ∃ t, Run c p s t ∧ post c p s t

def ReferenceClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ HeapFree.Outcome c.q.heap ∧ t.mem = (result c p s).mem)
def ABIClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller)
def MemoryClaim : Prop :=
  Results (fun c p s t => Footprint c p s t ∧ Safe c)
def TerminationClaim : Prop :=
  Results (fun c p s t => (events c).length ≤ 946 ∧ (HeapFree.reference c.q.heap).length ≤ 108 ∧ ∀ u, Run c p s u → u = t)
def DisclosureClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ t.mem = (result c p s).mem)
def EffectsClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧ t.mem = (result c p s).mem)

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
    HeapFree.RISCV64.sites.all (fun s => HeapFree.RISCV64.timingSafe s.scalar) = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ConnFree.RISCV64
