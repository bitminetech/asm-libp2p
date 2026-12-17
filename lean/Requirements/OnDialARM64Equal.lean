import Models.OnDialARM64Contract

namespace Libp2p.OnDial.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
open scoped Classical

def timingSafe : Instr → Bool
  | .stp .W64 _ _ (.Offset _ _) | .moveWide .W64 .MOVK _ _ _
  | .addSubShift .W64 .ADD _ _ _ .LSL 32 | .logicalShift .W64 .ORR _ _ _ .LSL 32
  | .dataProc3 .W64 .MADD _ _ _ .xzr | .addSubImm .W64 .SUBS .xzr _ _ false
  | .addSubShift .W64 .ADD _ _ _ .LSL 10
  | .ldr .W32 .B8 false .x12 (.RegOffset _ _ .UXTX 0)
  | .str .B8 .x12 (.RegOffset _ _ .UXTX 0)
  | .addSubImm .W64 .SUB .x9 .x9 1 false | .cbz .W64 false .x9 _
  | .bCond .CC _ => true
  | i => ConnNew.ARM64.timingSafe i

inductive Record where
  | code (es : List Observation)
  | allocate (localSteps : List Observation) (lookup : List AllocSlot.ARM64.Observation)
      (heap : List Observation)
  | free (es : List Observation)

noncomputable def report (b : Word) (s : State) (q : Request) (u : State) : Block → Record
  | .code index path => .code (path.map (eventAt b s q index))
  | .allocate =>
    .allocate ((ConnNew.ARM64.stages q.allocation).map (ConnNew.ARM64.event (b+70608) u q.allocation))
      (ConnNew.ARM64.lookupTrace (b+70608) u q.allocation)
      (if ConnNew.needsHeap q.allocation then ConnNew.ARM64.heapTrace (b+70608) u q.allocation else [])
  | .free => .free (ConnFree.ARM64.events (b-1024) u q.release)

def Record.cost : Record → Nat
  | .code es | .free es => es.length
  | .allocate es lookup heap => es.length + lookup.length + heap.length

def Observed (b : Word) (s : State) (q : Request) (t v : State) : List Block → List Record → Prop
  | [], records => t = v ∧ records = []
  | k::ks, records => ∃ u rest, Piece b s q t u k ∧ records = report b s q t k :: rest ∧
      Observed b s q u v ks rest

structure Public (s t : State) (q z : Request) : Prop where
  state : ptr s = ptr t
  input : arg s = arg t
  stack : s.sp = t.sp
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

def PublicTraceClaim : Prop := ∀ b s t q z, CallBoundary b s q → CallBoundary b t z → Public s t q z →
  ∃ x y records, Run b s x q ∧ Run b t y z ∧
    Observed b s q s x (route q) records ∧ Observed b t z t y (route z) records

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q → ∃ t, Run b s t q ∧ post b s t q

def ReferenceClaim : Prop :=
  Results (fun b s t q => Agrees b s t q)
def ABIClaim : Prop :=
  Results (fun _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _b s t q => Footprint s t q ∧
    Discv5.Baseline.Equal ConnNew.ARM64.requirements ∧
    Discv5.Baseline.Equal ConnFree.ARM64.requirements)
def TerminationClaim : Prop :=
  Results (fun b s t q =>
    (∀ u, Run b s u q → u = t) ∧
    ∃ records, Observed b s q s t (route q) records ∧
      (records.map Record.cost).sum ≤ 4960 + 5*q.idLen + 11*q.allocation.table.heads.length)
def DisclosureClaim : Prop := ReferenceClaim
def EffectsClaim : Prop :=
  Results (fun b s t q => Preserved s t ∧ Agrees b s t q)

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧
    ConnNew.ARM64.requirements.timing ∧ ConnFree.ARM64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.OnDial.ARM64
