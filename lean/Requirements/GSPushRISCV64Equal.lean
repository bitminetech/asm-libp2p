import Models.GSPushRISCV64Contract
import Requirements.HeapFreeRISCV64Equal

noncomputable section
namespace Libp2p.GSPush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

def tagPhase (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some (c.frame,8)),
   event c.base 2 (some (c.input+8,8)),
   event c.base 3,
   event c.base 4 (some (record c.state c.q,8)),
   event c.base 5,
   event c.base 6,
   event c.base 7]

def flagsPhase (c : Call) : List Observation :=
  [event c.base 8 (some (record c.state c.q+72,8)),
   event c.base 9,
   event c.base 10]

def peerPhase (c : Call) : List Observation :=
  [event c.base 11 (some (record c.state c.q+80,8)),
   event c.base 12,
   event c.base 13]

def sizePhase (c : Call) : List Observation :=
  [event c.base 14 (some (c.state+1312,8)),
   event c.base 15,
   event c.base 16,
   event c.base 17,
   event c.base 18,
   event c.base 19 (some (stream c.state c.q+104,8)),
   event c.base 20 (some (c.state+720,8)),
   event c.base 21]

def chunkPhase (c : Call) : List Observation :=
  [event c.base 22 (some (c.input,8)),
   event c.base 23,
   event c.base 24 (some (chunk c.state c.q+8,8)),
   event c.base 25,
   event c.base 26 (some (stream c.state c.q+96,8)),
   event c.base 27]

def emptyPhase (c : Call) : List Observation :=
  [event c.base 30]

def fullPhase (c : Call) : List Observation :=
  [event c.base 28,
   event c.base 29]

def attachPhase (c : Call) : List Observation :=
  [event c.base 31 (some (link c.state c.q,8)),
   event c.base 32 (some (stream c.state c.q+96,8)),
   event c.base 33 (some (stream c.state c.q+104,8)),
   event c.base 34,
   event c.base 35 (some (c.input+8,8)),
   event c.base 36,
   event c.base 37]

def releasePhase (c : Call) : List Observation :=
  [event c.base 38 (some (c.input+8,8)),
   event c.base 39]

def afterCall (c : Call) : List Observation :=
  [event c.base 40 (some (c.frame,8)),
   event c.base 41,
   event c.base 42]


def gates (c : Call) :=
  tagPhase c ++
  if c.q.tag >>> 32 ≠ 1 then [] else
    flagsPhase c ++
    if c.q.flags &&& 2#64 = 0 then [] else
      peerPhase c ++ if c.q.outbound = -1 then [] else sizePhase c

def appendTrace (c : Call) :=
  chunkPhase c ++ (if c.q.tail = -1 then emptyPhase c else fullPhase c) ++ attachPhase c

def before (c : Call) :=
  gates c ++ if accept c.q then appendTrace c else releasePhase c

def events (c : Call) := before c ++ (if accept c.q then [] else HeapFree.RISCV64.events c.leaf) ++ afterCall c

def Run (c : Call) (p : Mapping) (s t : Machine) :=
  ∃ u v, Segment c.base c.caller s (before c) u ∧
    (if accept c.q then v = u else HeapFree.RISCV64.Boundary c.leaf p u ∧
      HeapFree.RISCV64.Run c.leaf u v) ∧ Segment c.base c.caller v (afterCall c) t

def Safe (c : Call) : Prop :=
  (∀ o ∈ before c ++ afterCall c, ∀ a n, o.data = some (a,n) →
    c.readable a n) ∧ (¬accept c.q → HeapFree.RISCV64.Safe c.leaf)

def timingSafe (instruction : instruction) : Bool :=
  match instruction with
  | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8) | .MUL _ | .SHIFTIOP (_,_,_,.SRLI) | .ITYPE (_,_,_,.ANDI)
  | .BTYPE (_,_,_,.BLTU) | .BTYPE (_,_,_,.BEQ) | .BTYPE (_,_,_,.BNE) | .JAL (_, .Regidx 0) | .RTYPE (_,_,_,.ADD)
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
  Results (fun c p s t => (events c).length ≤ 980 ∧ (HeapFree.reference c.q.heap).length ≤ 108 ∧ ∀ u, Run c p s u → u = t)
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

end Libp2p.GSPush.RISCV64
