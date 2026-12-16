import Models.StreamNewARM64Contract

namespace Libp2p.StreamNew.ARM64
open Arm64
open VarintLength.ARM64 (ambient)
open scoped Classical

def timingSafe : Instr → Bool
  | .stp .W64 _ _ (.Offset .sp _) | .stp .W64 _ _ (.PreIndex .sp _)
  | .ldp .W64 false _ _ (.Offset _ _) | .ldp .W64 false _ _ (.PostIndex .sp _)
  | .cbz .W64 false _ _ | .bl _ | .bitfield .W64 .UBFM _ _ 8 63
  | .logicalShift .W64 .AND _ _ _ .LSL 0 | .dataProc3 .W64 .MADD _ _ _ _
  | .bitfield .W64 .UBFM _ _ 5 36 | .moveWide .W64 .MOVK _ _ _
  | .addSubShift .W64 .SUB _ _ _ .LSL 0 => true
  | i => HeapAlloc.ARM64.timingSafe i

noncomputable def stages (q : Request) := startPath ++ selectPath ++
  (if slot q = 0 then [] else publishPath) ++
  (if slot q = 0 ∨ q.head = -1 then [] else backPath) ++ exitPath

def lookupTrace (b : Word) (s : State) (q : Request) :=
  AllocSlot.ARM64.events (b-30784) (probe b s q) q.table

noncomputable def cost (b : Word) (s : State) (q : Request) :=
  (stages q).length + (lookupTrace b s q).length

def PublicTraceClaim : Prop := ∀ b s t q r,
  CallBoundary b s q → CallBoundary b t r →
  AllocSlot.SameLayout q.table r.table → slot q = slot r → conn q = conn r → q.head = r.head →
  ptr s = ptr t → arg s = arg t → out s = out t → s.sp = t.sp →
  ∃ x y, Run b s x q ∧ Run b t y r ∧
    (stages q).map (event b s q) = (stages r).map (event b t r) ∧
    lookupTrace b s q = lookupTrace b t r

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q →
    ∃ t, Run b s t q ∧ post b s t q

def ReferenceClaim : Prop :=
  Results (fun _b s t q => ptr t = 0 ∧ Outcome q ∧ t.mem = result s q)
def ABIClaim : Prop :=
  Results (fun _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _b s t q => Footprint s t q ∧ Discv5.Baseline.Equal AllocSlot.ARM64.requirements)
def TerminationClaim : Prop :=
  Results (fun b s t q => cost b s q ≤ 1350 + 11*q.table.heads.length ∧
    ∀ u, Run b s u q → u = t)
def DisclosureClaim : Prop :=
  Results (fun _b s t q => ptr t = 0 ∧ t.mem = result s q)
def EffectsClaim : Prop :=
  Results (fun _b s t q => Preserved s t ∧ t.mem = result s q)

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧ AllocSlot.ARM64.requirements.timing ∧
    PublicTraceClaim
  effects := EffectsClaim

end Libp2p.StreamNew.ARM64
