import Requirements.StreamResetRISCV64Equal
import Requirements.OnStreamCloseRISCV64Equal
import Models.OnStreamResetRISCV64Contract
import Requirements.HeapFreeRISCV64Equal

noncomputable section
namespace Libp2p.OnStreamReset.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

def entry (c : Call) := [event c.base 0,event c.base 1 (some (c.frame,8))]
def probe (c : Call) := OnStreamClose.route c.q.row
  [event c.base 2 (some (c.input+16,8)),event c.base 3,event c.base 4,event c.base 5 (some (c.state+1320,8)),event c.base 6]
  [event c.base 7,event c.base 8,event c.base 9 (some (c.state+1312,8)),event c.base 10,event c.base 11,event c.base 12 (some (c.record,8)),event c.base 13,event c.base 14,event c.base 15,event c.base 16]
  [event c.base 17,event c.base 18]
  [event c.base 19 (some (c.record+32,8)),event c.base 20,event c.base 21]
  [event c.base 22 (some (c.record+24,8)),event c.base 23,event c.base 24] [] []
def send (c : Call) := [event c.base 25 (some (c.slot,8)),event c.base 26,event c.base 27]
def resume (c : Call) := [event c.base 28,event c.base 29 (some (c.frame,8)),event c.base 30,event c.base 31]
def events (c : Call) := entry c ++ probe c ++
  (if found c.q then send c ++ StreamReset.RISCV64.events c.child else []) ++ resume c

def Run (c : Call) (p : Mapping) (s t : Machine) :=
  ∃ u v, Segment c.base c.caller s (entry c) u ∧ Segment c.base c.caller u (probe c) v ∧
    if found c.q then ∃ w x, Segment c.base c.caller v (send c) w ∧
      StreamReset.RISCV64.Boundary c.child p w ∧ StreamReset.RISCV64.Run c.child p w x ∧
      Segment c.base c.caller x (resume c) t
    else Segment c.base c.caller v (resume c) t

def Safe (c : Call) : Prop :=
  (∀ o ∈ entry c ++ probe c ++ resume c, ∀ a n, o.data = some (a,n) → c.readable a n) ∧
  (found c.q → (∀ o ∈ send c, ∀ a n, o.data = some (a,n) → c.readable a n) ∧ StreamReset.RISCV64.Safe c.child)

def timingSafe (i : instruction) := StreamReset.RISCV64.timingSafe i || OnStreamClose.RISCV64.timingSafe i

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
  Results (fun c p s t => (events c).length ≤ 51 + 942*c.q.reset.nodes.length ∧
    (found c.q → ∀ h ∈ c.q.reset.nodes, (HeapFree.reference h).length ≤ 108) ∧ ∀ u, Run c p s u → u = t)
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
    StreamReset.RISCV64.sites.all (fun s => StreamReset.RISCV64.timingSafe s.scalar) = true ∧
    HeapFree.RISCV64.sites.all (fun s => HeapFree.RISCV64.timingSafe s.scalar) = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.OnStreamReset.RISCV64
