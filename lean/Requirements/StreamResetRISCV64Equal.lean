import Models.StreamResetRISCV64Contract
import Requirements.HeapFreeRISCV64Equal

noncomputable section
namespace Libp2p.StreamReset.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

def entry (c : Call) :=
  [event c.base 0,event c.base 1 (some (c.frame,8)),event c.base 2 (some (c.frame+8,8)),
   event c.base 3 (some (c.input,8)),event c.base 4,event c.base 5 (some (c.frame+24,8))]
def before (c : Call) (h : Node) :=
  [event c.base 6 (some (c.record+88,8)),event c.base 7,event c.base 8,event c.base 9,
   event c.base 10 (some (c.state+h.offset,8)),event c.base 11 (some (c.record+88,8)),
   event c.base 12 (some (c.slot,8)),event c.base 13,event c.base 14]
def resume (c : Call) := [event c.base 15 (some (c.frame+8,8)),event c.base 16 (some (c.frame+24,8)),
   event c.base 17]
def exitPath (c : Call) :=
  [event c.base 6 (some (c.record+88,8)),event c.base 7,event c.base 8,
   event c.base 18 (some (c.record+96,8)),event c.base 19 (some (c.record+104,8)),
   event c.base 20 (some (c.record+24,8)),event c.base 21,event c.base 22,
   event c.base 23 (some (c.record+24,8)),event c.base 24,
   event c.base 25 (some (c.frame,8)),event c.base 26,event c.base 27]
def visits (c : Call) : List Node → List Observation
  | [] => exitPath c
  | h::xs => before c h ++ HeapFree.RISCV64.events (c.child h) ++ resume c ++ visits c xs
def events (c : Call) := entry c ++ visits c c.q.nodes

def Loop (c : Call) (p : Mapping) : List Node → Machine → Machine → Prop
  | [], m, t => Segment c.base c.caller m (exitPath c) t
  | h::xs, m, t => ∃ u v w, Segment c.base c.caller m (before c h) u ∧
    HeapFree.RISCV64.Boundary (c.child h) p u ∧ HeapFree.RISCV64.Run (c.child h) u v ∧
    Segment c.base c.caller v (resume c) w ∧ Loop c p xs w t

def Run (c : Call) (p : Mapping) (s t : Machine) :=
  ∃ u, Segment c.base c.caller s (entry c) u ∧ Loop c p c.q.nodes u t

def Safe (c : Call) : Prop :=
  (∀ o ∈ entry c ++ exitPath c, ∀ a n, o.data = some (a,n) → c.readable a n) ∧
  ∀ h ∈ c.q.nodes, (∀ o ∈ before c h ++ resume c, ∀ a n, o.data = some (a,n) → c.readable a n) ∧
    HeapFree.RISCV64.Safe (c.child h)

def timingSafe (instruction : instruction) : Bool :=
  match instruction with
  | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8) | .BTYPE (_,_,_,.BEQ) | .RTYPE (_,_,_,.ADD)
  | .ITYPE (_,_,_,.ORI) | .ITYPE (_,_,_,.ANDI)
  | .ITYPE (_,_,_,.ADDI) | .JAL (_, .Regidx 0) | .JAL (_, .Regidx 1) | .JALR (0, .Regidx 1, .Regidx 0) => true
  | _ => false

def PublicTraceClaim : Prop := ∀ c p s t, Boundary c p s → Boundary c p t →
  ∃ a b, Run c p s a ∧ Run c p t b ∧
    ∀ u v, Run c p s u → Run c p t v → u.regs.get? .x10 = v.regs.get? .x10

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s →
    ∃ t, Run c p s t ∧ post c p s t

def ReferenceClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ Outcome c.q ∧ t.mem = (result c p s).mem)
def ABIClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller)
def MemoryClaim : Prop :=
  Results (fun c p s t => Footprint c p s t ∧ Safe c)
def TerminationClaim : Prop :=
  Results (fun c p s t => (events c).length ≤ 19 + 942*c.q.nodes.length ∧
    (∀ h ∈ c.q.nodes, (HeapFree.reference h).length ≤ 108) ∧ ∀ u, Run c p s u → u = t)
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

end Libp2p.StreamReset.RISCV64
