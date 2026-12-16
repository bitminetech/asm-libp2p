import Requirements.GSRpcRISCV64Equal
import Requirements.GSPushRISCV64Equal
import Models.GSSendPruneRISCV64Contract
import Requirements.GSAllocRISCV64Equal

noncomputable section
namespace Libp2p.GSSendPrune.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.full x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

def initial (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some (c.frame,8)),
   event c.base 2 (some (c.frame+8,8)),
   event c.base 3 (some (c.frame+16,8)),
   event c.base 4 (some (c.input+48,8)),
   event c.base 5,
   event c.base 6 (some (topicSlot c.state c.q+16,8)),
   event c.base 7]

def innerRound (c : Call) : List Observation :=
  [event c.base 8,
   event c.base 9,
   event c.base 10]

def readBackoff (c : Call) : List Observation :=
  [event c.base 11 (some (c.input+64,8)),
   event c.base 12]

def backoffRound (c : Call) : List Observation :=
  [event c.base 13,
   event c.base 14,
   event c.base 15]

def saveBody (c : Call) : List Observation :=
  [event c.base 16 (some (c.input+56,8)),
   event c.base 17,
   event c.base 18]

def outerRound (c : Call) : List Observation :=
  [event c.base 19,
   event c.base 20,
   event c.base 21]

def reservePhase (c : Call) : List Observation :=
  [event c.base 22 (some (c.input+16,8)),
   event c.base 23,
   event c.base 24 (some (c.input+24,8)),
   event c.base 25]

def checkPhase (c : Call) : List Observation :=
  [event c.base 26 (some (c.frame+16,8)),
   event c.base 27 (some (c.input+8,8)),
   event c.base 28]

def prepareWrite (c : Call) (a : Word) : List Observation :=
  [event c.base 29 (some (c.frame+8,8)),
   event c.base 30,
   event c.base 31,
   event c.base 32 (some (a,1)),
   event c.base 33,
   event c.base 34 (some (c.input+56,8)),
   event c.base 35]

def outerMore (c : Call) (a : Word) : List Observation :=
  [event c.base 36,
   event c.base 37,
   event c.base 38 (some (a,1)),
   event c.base 39,
   event c.base 40,
   event c.base 41]

def outerLast (c : Call) (a : Word) : List Observation :=
  [event c.base 36,
   event c.base 42 (some (a,1)),
   event c.base 43]

def innerMore (c : Call) (a : Word) : List Observation :=
  [event c.base 50,
   event c.base 51,
   event c.base 52 (some (a,1)),
   event c.base 53,
   event c.base 54,
   event c.base 55]

def innerLast (c : Call) (a : Word) : List Observation :=
  [event c.base 50,
   event c.base 56 (some (a,1)),
   event c.base 57]

def writeKey (c : Call) (a : Word) : List Observation :=
  [event c.base 44,
   event c.base 45 (some (a,1)),
   event c.base 46,
   event c.base 47 (some (c.input+48,8)),
   event c.base 48,
   event c.base 49 (some (topicSlot c.state c.q+16,8))]

def prepareCopy (c : Call) : List Observation :=
  [event c.base 58 (some (c.input+48,8)),
   event c.base 59,
   event c.base 60 (some (topicSlot c.state c.q+16,8)),
   event c.base 61]

def copyByte (c : Call) (src : Word) (a : Word) : List Observation :=
  [event c.base 62,
   event c.base 63 (some (src,1)),
   event c.base 64 (some (a,1)),
   event c.base 65,
   event c.base 66,
   event c.base 67,
   event c.base 68]

def copyDone (c : Call) : List Observation :=
  [event c.base 62]

def writeBackoff (c : Call) (a : Word) : List Observation :=
  [event c.base 69,
   event c.base 70 (some (a,1)),
   event c.base 71,
   event c.base 72 (some (c.input+64,8)),
   event c.base 73]

def backoffMore (c : Call) (a : Word) : List Observation :=
  [event c.base 74,
   event c.base 75,
   event c.base 76 (some (a,1)),
   event c.base 77,
   event c.base 78,
   event c.base 79]

def backoffLast (c : Call) (a : Word) : List Observation :=
  [event c.base 74,
   event c.base 80 (some (a,1)),
   event c.base 81]

def queuePhase (c : Call) : List Observation :=
  [event c.base 82,
   event c.base 83 (some (c.input+40,8)),
   event c.base 84 (some (c.input+8,8)),
   event c.base 85]

def exitPhase (c : Call) : List Observation :=
  [event c.base 86,
   event c.base 87 (some (c.frame,8)),
   event c.base 88,
   event c.base 89]

open GSRpc (steps writes code)

def copies (c : Call) (src a : Word) : Nat → List Observation
  | 0 => copyDone c
  | n+1 => copyByte c src a ++ copies c (src+1) (a+1) n

def before (c : Call) :=
  initial c ++ steps (innerRound c) (innerRound c) (code (count c.q)).length ++ readBackoff c ++
    steps (backoffRound c) (backoffRound c) (code c.q.seconds).length ++ saveBody c ++
    steps (outerRound c) (outerRound c) (code (inner c.q)).length ++ reservePhase c
def Call.keyAt (c : Call) := c.origin + 1 + word (code (inner c.q)).length
def Call.nameAt (c : Call) := c.keyAt + 1 + word (code (count c.q)).length
def Call.backoffAt (c : Call) := c.nameAt + word c.q.name.length
def fillPhase (c : Call) :=
  prepareWrite c c.origin ++ writes (outerMore c) (outerLast c) (c.origin+1) (code (inner c.q)).length ++
  writeKey c c.keyAt ++ writes (innerMore c) (innerLast c) (c.keyAt+1) (code (count c.q)).length ++
  prepareCopy c ++ copies c (source c.state c.q) c.nameAt c.q.name.length ++
  writeBackoff c c.backoffAt ++ writes (backoffMore c) (backoffLast c) (c.backoffAt+1) (code c.q.seconds).length ++ queuePhase c

def localTrace (c : Call) :=
  before c ++ checkPhase c ++ (if place c.q = 0 then [] else fillPhase c) ++ exitPhase c

def events (c : Call) :=
  before c ++ GSRpc.RISCV64.events c.reserve ++ checkPhase c ++
    (if place c.q = 0 then [] else fillPhase c ++ GSPush.RISCV64.events c.publish) ++ exitPhase c

def Dispatch (c : Call) (p : Mapping) (t u : Machine) :=
  if place c.q = 0 then u = t else
    ∃ x, Segment c.base c.caller t (fillPhase c) x ∧
      GSPush.RISCV64.Boundary c.publish p x ∧ GSPush.RISCV64.Run c.publish p x u

def Body (c : Call) (p : Mapping) (t u : Machine) :=
  ∃ x y z, Segment c.base c.caller t (before c) x ∧
      GSRpc.RISCV64.Boundary c.reserve p x ∧ GSRpc.RISCV64.Run c.reserve p x y ∧
      Segment c.base c.caller y (checkPhase c) z ∧ Dispatch c p z u

def Run (c : Call) (p : Mapping) (s t : Machine) :=
  ∃ v, Body c p s v ∧
    Segment c.base c.caller v (exitPhase c) t

def Safe (c : Call) : Prop :=
  (∀ o ∈ localTrace c, ∀ a n, o.data = some (a,n) → c.allowed a n) ∧
    (GSRpc.RISCV64.Safe c.reserve ∧
      (place c.q ≠ 0 → GSPush.RISCV64.Safe c.publish))

def timingSafe (instruction : instruction) : Bool :=
  match instruction with
  | .LOAD (_,_,_,true,1) | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8) | .RTYPE (_,_,_,.SUB) | .SHIFTIOP (_,_,_,.SRLI) | .SHIFTIOP (_,_,_,.SLLI) | .ITYPE (_,_,_,.ORI) | .STORE (_,_,_,1)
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
  Results (fun c p s t => (events c).length ≤ 7000 ∧ ∀ u, Run c p s u → u = t)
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
    GSRpc.RISCV64.requirements.timing ∧ GSPush.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.GSSendPrune.RISCV64
