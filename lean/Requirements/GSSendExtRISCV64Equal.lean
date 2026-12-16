import Requirements.GSRpcRISCV64Equal
import Requirements.GSPushRISCV64Equal
import Models.GSSendExtRISCV64Contract
import Requirements.GSAllocRISCV64Equal

noncomputable section
namespace Libp2p.GSSendExt.RISCV64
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
   event c.base 4 (some (c.state+1216,8)),
   event c.base 5]

def reservePhase (c : Call) : List Observation :=
  [event c.base 6,
   event c.base 7 (some (c.input+16,8)),
   event c.base 8,
   event c.base 9 (some (c.input+24,8)),
   event c.base 10]

def checkPhase (c : Call) : List Observation :=
  [event c.base 11 (some (c.frame+16,8)),
   event c.base 12 (some (c.input+8,8)),
   event c.base 13]

def fillPhase (c : Call) (a : Word) : List Observation :=
  [event c.base 14 (some (c.frame+8,8)),
   event c.base 15,
   event c.base 16,
   event c.base 17 (some (a+0,1)),
   event c.base 18,
   event c.base 19 (some (a+1,1)),
   event c.base 20,
   event c.base 21 (some (a+2,1)),
   event c.base 22,
   event c.base 23 (some (a+3,1)),
   event c.base 24 (some (c.input+40,8)),
   event c.base 25 (some (c.input+8,8)),
   event c.base 26]

def exitPhase (c : Call) : List Observation :=
  [event c.base 27,
   event c.base 28 (some (c.frame,8)),
   event c.base 29,
   event c.base 30]


def localTrace (c : Call) :=
  initial c ++ (if c.q.enabled = 0 then [] else
    reservePhase c ++ checkPhase c ++ (if place c.q = 0 then [] else fillPhase c c.origin)) ++ exitPhase c

def events (c : Call) :=
  initial c ++ (if c.q.enabled = 0 then [] else
    reservePhase c ++ GSRpc.RISCV64.events c.reserve ++ checkPhase c ++
      (if place c.q = 0 then [] else fillPhase c c.origin ++ GSPush.RISCV64.events c.publish)) ++ exitPhase c

def Dispatch (c : Call) (p : Mapping) (t u : Machine) :=
  if place c.q = 0 then u = t else
    ∃ x, Segment c.base c.caller t (fillPhase c c.origin) x ∧
      GSPush.RISCV64.Boundary c.publish p x ∧ GSPush.RISCV64.Run c.publish p x u

def Body (c : Call) (p : Mapping) (t u : Machine) :=
  if c.q.enabled = 0 then u = t else
    ∃ x y z, Segment c.base c.caller t (reservePhase c) x ∧
      GSRpc.RISCV64.Boundary c.reserve p x ∧ GSRpc.RISCV64.Run c.reserve p x y ∧
      Segment c.base c.caller y (checkPhase c) z ∧ Dispatch c p z u

def Run (c : Call) (p : Mapping) (s t : Machine) :=
  ∃ u v, Segment c.base c.caller s (initial c) u ∧ Body c p u v ∧
    Segment c.base c.caller v (exitPhase c) t

def Safe (c : Call) : Prop :=
  (∀ o ∈ localTrace c, ∀ a n, o.data = some (a,n) → c.allowed a n) ∧
    (c.q.enabled ≠ 0 → GSRpc.RISCV64.Safe c.reserve ∧
      (place c.q ≠ 0 → GSPush.RISCV64.Safe c.publish))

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
  Results (fun c p s t => (events c).length ≤ 4020 ∧ ∀ u, Run c p s u → u = t)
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

end Libp2p.GSSendExt.RISCV64
