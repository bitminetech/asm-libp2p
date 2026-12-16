import Models.ConnNewARM64Contract

namespace Libp2p.ConnNew.ARM64
open Arm64
open VarintLength.ARM64 (ambient)
open scoped Classical

def timingSafe : Instr → Bool
  | .stp .W64 _ _ (.Offset .sp _) | .stp .W64 _ _ (.PreIndex .sp _)
  | .ldp .W64 false _ _ (.Offset _ _) | .ldp .W64 false _ _ (.PostIndex .sp _)
  | .cbz .W64 true _ _ | .bl _ | .logicalImm .W64 .ANDS .xzr _ _
  | .logicalImm .W64 .AND _ _ _ => true
  | i => HeapAlloc.ARM64.timingSafe i

noncomputable def stages (q : Request) := startPath ++ selectPath q ++
  (if needsHeap q then heapPath ++ receivePath q else []) ++
  (if offset q = 0 then [] else publishPath) ++ exitPath

def lookupTrace (b : Word) (s : State) (q : Request) :=
  AllocSlot.ARM64.events (b-95472) (probe b s q) q.table

noncomputable def cost (b : Word) (s : State) (q : Request) :=
  (stages q).length + (lookupTrace b s q).length +
    (if needsHeap q then (heapTrace b s q).length else 0)

def PublicTraceClaim : Prop := ∀ b s t q r,
  CallBoundary b s q → CallBoundary b t r →
  AllocSlot.SameLayout q.table r.table → slot q = slot r → quic q = quic r → q.heap = r.heap →
  ptr s = ptr t → arg s = arg t → out s = out t → s.sp = t.sp →
  ∃ x y, Run b s x q ∧ Run b t y r ∧
    (stages q).map (event b s q) = (stages r).map (event b t r) ∧
    lookupTrace b s q = lookupTrace b t r ∧ heapTrace b s q = heapTrace b t r

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q →
    ∃ t, Run b s t q ∧ post b s t q

def ReferenceClaim : Prop :=
  Results (fun _b s t q => ptr t = 0 ∧ Outcome q ∧ t.mem = result s q)
def ABIClaim : Prop :=
  Results (fun _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _b s t q => Footprint s t q ∧ Discv5.Baseline.Equal AllocSlot.ARM64.requirements ∧
    Discv5.Baseline.Equal HeapAlloc.ARM64.requirements)
def TerminationClaim : Prop :=
  Results (fun b s t q => cost b s q ≤ 3925 + 11*q.table.heads.length ∧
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
    HeapAlloc.ARM64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ConnNew.ARM64
