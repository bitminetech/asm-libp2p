import Requirements.GSRpcRISCV64Equal
import Requirements.GSPushRISCV64Equal
import Models.GSSendPartialRISCV64Contract
import Requirements.GSAllocRISCV64Equal

noncomputable section
namespace Libp2p.GSSendPartial.RISCV64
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
   event c.base 4 (some (c.frame+24,8)),
   event c.base 5]

def sizeKey (c : Call) (d : Word) : List Observation :=
  [event c.base 6 (some (d+48,8)),
   event c.base 7]

def lengthStart (c : Call) (d : Word) : List Observation :=
  [event c.base 8 (some (d+56,8)),
   event c.base 9,
   event c.base 10]

def outerRound (c : Call) : List Observation :=
  [event c.base 11,
   event c.base 12,
   event c.base 13]

def sizeNext (c : Call) : List Observation :=
  [event c.base 14,
   event c.base 15]

def reservePhase (c : Call) : List Observation :=
  [event c.base 16 (some (c.frame+16,8)),
   event c.base 17 (some (c.input+16,8)),
   event c.base 18,
   event c.base 19 (some (c.input+24,8)),
   event c.base 20]

def checkPhase (c : Call) : List Observation :=
  [event c.base 21 (some (c.frame+16,8)),
   event c.base 22 (some (c.input+8,8)),
   event c.base 23]

def prepareWrite (c : Call) : List Observation :=
  [event c.base 24 (some (c.frame+8,8)),
   event c.base 25,
   event c.base 26 (some (c.frame+24,8))]

def readKey (c : Call) (d : Word) : List Observation :=
  [event c.base 27 (some (d+48,8)),
   event c.base 28]

def writeKey (c : Call) (d a : Word) : List Observation :=
  [event c.base 29 (some (a,1)),
   event c.base 30,
   event c.base 31 (some (d+56,8))]

def outerMore (c : Call) (a : Word) : List Observation :=
  [event c.base 33,
   event c.base 34,
   event c.base 35 (some (a,1)),
   event c.base 36,
   event c.base 37,
   event c.base 38]

def outerLast (c : Call) (a : Word) : List Observation :=
  [event c.base 33,
   event c.base 39 (some (a,1)),
   event c.base 40]

def prepareCopy (c : Call) (d : Word) : List Observation :=
  [event c.base 41 (some (d+64,8)),
   event c.base 42,
   event c.base 43 (some (d+56,8))]

def copyByte (c : Call) (src a : Word) : List Observation :=
  [event c.base 44,
   event c.base 45 (some (src,1)),
   event c.base 46 (some (a,1)),
   event c.base 47,
   event c.base 48,
   event c.base 49,
   event c.base 50]

def copyDone (c : Call) : List Observation :=
  [event c.base 44]

def writeNext (c : Call) : List Observation :=
  [event c.base 51,
   event c.base 52]

def queuePhase (c : Call) : List Observation :=
  [event c.base 53 (some (c.frame+8,8)),
   event c.base 54 (some (c.frame+16,8)),
   event c.base 55 (some (c.input+40,8)),
   event c.base 56 (some (c.input+8,8)),
   event c.base 57]

def exitPhase (c : Call) : List Observation :=
  [event c.base 58,
   event c.base 59 (some (c.frame,8)),
   event c.base 60,
   event c.base 61]

def threshold (c : Call) : List Observation :=
  [event c.base 32]

open GSRpc (steps writes code)

def copies (c : Call) (src a : Word) : Nat → List Observation
  | 0 => copyDone c
  | n+1 => copyByte c src a ++ copies c (src+1) (a+1) n

def measure (c : Call) (d : Word) : List Part → List Observation
  | [] => sizeKey c d
  | f::fs => sizeKey c d ++ lengthStart c d ++
      steps (outerRound c) (outerRound c) (code f.size).length ++ sizeNext c ++ measure c (d+24) fs

def emitParts (c : Call) (src d a : Word) : List Part → List Observation
  | [] => readKey c d
  | f::fs => readKey c d ++ writeKey c d a ++ threshold c ++
      writes (outerMore c) (outerLast c) (a+1) (code f.size).length ++ prepareCopy c d ++
      copies c (src+f.offset) (a+1+word (code f.size).length) f.bytes.length ++ writeNext c ++
      emitParts c src (d+24) (a+word f.encode.length) fs

def before (c : Call) := initial c ++ measure c c.input c.q.parts ++ reservePhase c
def fillPhase (c : Call) :=
  prepareWrite c ++ emitParts c c.eventPtr c.input c.origin c.q.parts ++ queuePhase c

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
  Results (fun c p s t => (events c).length ≤ 9000 + 8*(GSSendPartial.payload c.q).length ∧ ∀ u, Run c p s u → u = t)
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

end Libp2p.GSSendPartial.RISCV64
