import Models.ConnNewX86_64Contract

namespace Libp2p.ConnNew.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open scoped Classical

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .call (.rel _) => true
  | _ => HeapAlloc.X86_64.timingSafe i

noncomputable def stages (q : Request) := startPath ++ selectPath q ++
  (if needsHeap q then heapPath ++ receivePath q else []) ++
  (if offset q = 0 then [] else publishPath) ++ exitPath

def lookupTrace (b : Word) (s : Cpu) (q : Request) :=
  AllocSlot.X86_64.events (b-100816) (probe b s q) q.table

noncomputable def cost (b : Word) (s : Cpu) (q : Request) :=
  (stages q).length + (lookupTrace b s q).length +
    (if needsHeap q then (heapTrace b s q).length else 0)

def PublicTraceClaim : Prop := ∀ rights b s t q r,
  Boundary rights b s q → Boundary rights b t r →
  AllocSlot.SameLayout q.table r.table → slot q = slot r → quic q = quic r → q.heap = r.heap →
  ptr s = ptr t → arg s = arg t → out s = out t → s.regs.rsp = t.regs.rsp →
  ∃ x y, Run rights b s x q ∧ Run rights b t y r ∧
    (stages q).map (event b s q) = (stages r).map (event b t r) ∧
    lookupTrace b s q = lookupTrace b t r ∧ heapTrace b s q = heapTrace b t r

def Results (post : Rights → Word → Cpu → Cpu → Request → Prop) : Prop :=
  ∀ rights b s q, Boundary rights b s q →
    ∃ t, Run rights b s t q ∧ post rights b s t q

def ReferenceClaim : Prop :=
  Results (fun _r b s t q => t.regs.rax = 0 ∧ Outcome q ∧ t.mem = result b s q)
def ABIClaim : Prop :=
  Results (fun _r _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _r _b s t q => Footprint s t q ∧ Discv5.Baseline.Equal AllocSlot.X86_64.requirements ∧
    Discv5.Baseline.Equal HeapAlloc.X86_64.requirements)
def TerminationClaim : Prop :=
  Results (fun rights b s t q => cost b s q ≤ 3926 + 11*q.table.heads.length ∧
    ∀ u, Run rights b s u q → u = t)
def DisclosureClaim : Prop :=
  Results (fun _r b s t q => t.regs.rax = 0 ∧ t.mem = result b s q)
def EffectsClaim : Prop :=
  Results (fun _r b s t q => Preserved s t ∧ t.mem = result b s q)

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧ AllocSlot.X86_64.requirements.timing ∧
    HeapAlloc.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ConnNew.X86_64
