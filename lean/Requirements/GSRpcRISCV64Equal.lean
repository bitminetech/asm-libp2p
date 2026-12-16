import Models.GSRpcRISCV64Contract
import Requirements.GSAllocRISCV64Equal

noncomputable section
namespace Libp2p.GSRpc.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

def initial (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some (c.frame,8)),
   event c.base 2 (some (c.frame+8,8)),
   event c.base 3 (some (c.frame+16,8)),
   event c.base 4 (some (c.input+16,8)),
   event c.base 5]

def innerRound (c : Call) : List Observation :=
  [event c.base 6,
   event c.base 7,
   event c.base 8]

def saveBody (c : Call) : List Observation :=
  [event c.base 9 (some (c.input+32,8)),
   event c.base 10]

def outerRound (c : Call) : List Observation :=
  [event c.base 11,
   event c.base 12,
   event c.base 13]

def reserve (c : Call) : List Observation :=
  [event c.base 14 (some (c.input+8,8)),
   event c.base 15]

def checkChunk (c : Call) : List Observation :=
  [event c.base 16 (some (c.frame+16,8)),
   event c.base 17 (some (c.input,8)),
   event c.base 18]

def prepareWrite (c : Call) : List Observation :=
  [event c.base 19 (some (c.frame+8,8)),
   event c.base 20,
   event c.base 21,
   event c.base 22 (some (c.input+32,8)),
   event c.base 23]

def outerMore (c : Call) (a : Word) : List Observation :=
  [event c.base 24,
   event c.base 25,
   event c.base 26 (some (a,1)),
   event c.base 27,
   event c.base 28,
   event c.base 29]

def outerLast (c : Call) (a : Word) : List Observation :=
  [event c.base 24,
   event c.base 30 (some (a,1)),
   event c.base 31]

def innerMore (c : Call) (a : Word) : List Observation :=
  [event c.base 38,
   event c.base 39,
   event c.base 40 (some (a,1)),
   event c.base 41,
   event c.base 42,
   event c.base 43]

def innerLast (c : Call) (a : Word) : List Observation :=
  [event c.base 38,
   event c.base 44 (some (a,1)),
   event c.base 45]

def writeKey (c : Call) (a : Word) : List Observation :=
  [event c.base 32 (some (c.input+24,8)),
   event c.base 33,
   event c.base 34,
   event c.base 35 (some (a,1)),
   event c.base 36,
   event c.base 37 (some (c.input+16,8))]

def finishBytes (c : Call) : List Observation :=
  [event c.base 46]

def exitPhase (c : Call) : List Observation :=
  [event c.base 47 (some (c.input+8,8)),
   event c.base 48,
   event c.base 49 (some (c.frame,8)),
   event c.base 50,
   event c.base 51]

def keyAt (c : Call) := c.origin + word (code (body c.q)).length

def before (c : Call) :=
  initial c ++ steps (innerRound c) (innerRound c) (code c.q.length).length ++ saveBody c ++
  steps (outerRound c) (outerRound c) (code (body c.q)).length ++ reserve c

def writePhase (c : Call) :=
  prepareWrite c ++ writes (outerMore c) (outerLast c) (c.origin) (code (body c.q)).length ++
    writeKey c (keyAt c) ++ writes (innerMore c) (innerLast c) (keyAt c+1) (code c.q.length).length ++
    finishBytes c

def afterCall (c : Call) :=
  checkChunk c ++ (if chunk c.q = 0 then [] else writePhase c) ++ exitPhase c


def events (c : Call) := before c ++ GSAlloc.RISCV64.events c.leaf ++ afterCall c

def Run (c : Call) (p : Mapping) (s t : Machine) :=
  ∃ u v, Segment c.base c.caller s (before c) u ∧
    (GSAlloc.RISCV64.Boundary c.leaf p u ∧ GSAlloc.RISCV64.Run c.leaf u v) ∧
    Segment c.base c.caller v (afterCall c) t

def Safe (c : Call) : Prop :=
  (∀ o ∈ before c ++ afterCall c, ∀ a n, o.data = some (a,n) → c.allowed a n) ∧
    GSAlloc.RISCV64.Safe c.leaf

def timingSafe (instruction : instruction) : Bool :=
  match instruction with
  | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8) | .RTYPE (_,_,_,.SUB) | .SHIFTIOP (_,_,_,.SRLI) | .SHIFTIOP (_,_,_,.SLLI) | .ITYPE (_,_,_,.ORI) | .STORE (_,_,_,1)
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
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ Outcome c.q ∧ t.mem = (result c p s).mem)
def ABIClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller)
def MemoryClaim : Prop :=
  Results (fun c p s t => Footprint c p s t ∧ Safe c)
def TerminationClaim : Prop :=
  Results (fun c p s t => (events c).length ≤ 3000 ∧ ∀ u, Run c p s u → u = t)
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
    GSAlloc.RISCV64.sites.all (fun s => GSAlloc.RISCV64.timingSafe s.scalar) = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.GSRpc.RISCV64
