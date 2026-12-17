import Models.OnDialX86_64Contract

namespace Libp2p.OnDial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)
open scoped Classical

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .mov .b (.mem _) (.reg _ _) | .movx .zero .d .b .r11 (.mem _)
  | .jcc .e _ | .bin .sub .q (.reg .rax) (.imm 1)
  | .imulr .q _ (.reg _ _) none | .shift .shl .q _ (.imm8 _)
  | .bin .or .q (.reg _) (.reg _ _) | .jcc .b _ => true
  | _ => ConnNew.X86_64.timingSafe i

inductive Record where
  | code (es : List Observation)
  | allocate (localSteps : List Observation) (lookup : List Observation)
      (heap : List Observation)
  | free (es : List Observation)

noncomputable def report (b : Word) (s : Cpu) (q : Request) (u : Cpu) : Block → Record
  | .code index path => .code (path.map (eventAt b s q index))
  | .allocate =>
    .allocate ((ConnNew.X86_64.stages q.allocation).map (ConnNew.X86_64.event (b+74960) u q.allocation))
      (ConnNew.X86_64.lookupTrace (b+74960) u q.allocation)
      (if ConnNew.needsHeap q.allocation then ConnNew.X86_64.heapTrace (b+74960) u q.allocation else [])
  | .free => .free (ConnFree.X86_64.events (b-928) u q.release)

def Record.cost : Record → Nat
  | .code es | .free es => es.length
  | .allocate es lookup heap => es.length + lookup.length + heap.length

def Observed (r : Rights) (b : Word) (s : Cpu) (q : Request) (t v : Cpu) : List Block → List Record → Prop
  | [], records => t = v ∧ records = []
  | k::ks, records => ∃ u rest, Piece r b s q t u k ∧ records = report b s q t k :: rest ∧
      Observed r b s q u v ks rest

structure Public (s t : Cpu) (q z : Request) : Prop where
  state : ptr s = ptr t
  input : arg s = arg t
  stack : s.regs.rsp = t.regs.rsp
  actions : out s = out t
  time : clock s = clock t
  count : q.count = z.count
  size : q.size = z.size
  layout : AllocSlot.SameLayout q.allocation.table z.allocation.table
  selection : ConnNew.slot q.allocation = ConnNew.slot z.allocation
  idLen : q.idLen = z.idLen
  network : q.transport = z.transport
  transport : ConnNew.quic q.allocation = ConnNew.quic z.allocation
  heap : q.allocation.heap = z.allocation.heap
  rollback : drop q → q.release = z.release

def PublicTraceClaim : Prop := ∀ r b s t q z, Boundary r b s q → Boundary r b t z → Public s t q z →
  ∃ x y records, Run r b s x q ∧ Run r b t y z ∧
    Observed r b s q s x (route q) records ∧ Observed r b t z t y (route z) records

def Results (post : Rights → Word → Cpu → Cpu → Request → Prop) : Prop :=
  ∀ r b s q, Boundary r b s q → ∃ t, Run r b s t q ∧ post r b s t q

def ReferenceClaim : Prop :=
  Results (fun _r b s t q => Agrees b s t q)
def ABIClaim : Prop :=
  Results (fun _r _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _r _b s t q => Footprint s t q ∧
    Discv5.Baseline.Equal ConnNew.X86_64.requirements ∧
    Discv5.Baseline.Equal ConnFree.X86_64.requirements)
def TerminationClaim : Prop :=
  Results (fun r b s t q =>
    (∀ u, Run r b s u q → u = t) ∧
    ∃ records, Observed r b s q s t (route q) records ∧
      (records.map Record.cost).sum ≤ 4960 + 6*q.idLen + 11*q.allocation.table.heads.length)
def DisclosureClaim : Prop := ReferenceClaim
def EffectsClaim : Prop :=
  Results (fun _r b s t q => Preserved s t ∧ Agrees b s t q)

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧
    ConnNew.X86_64.requirements.timing ∧ ConnFree.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.OnDial.X86_64
