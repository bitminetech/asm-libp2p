import Requirements.HeapFreeARM64Equal
import Models.MuxEndFrameARM64Contract

namespace Libp2p.MuxEndFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)


def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .str .X64 _ (.Offset _ _)
  | .str .W32 _ (.Offset _ _) | .addSubShift .W64 .ADD _ _ _ .LSL 0
  | .addSubImm .W64 .ADD _ _ _ false | .stp .W64 _ _ (.PreIndex .sp _)
  | .ldp .W64 false _ _ (.PostIndex .sp _) | .bl _ | .ldr .W64 .X64 false _ (.UnscaledOffset _ _)
  | .addSubImm .W64 .ADDS _ _ _ false | .bCond .EQ _
  | .logicalShift .W64 .ORR _ _ _ .LSL 0 | .logicalShift .W64 .AND _ _ _ .LSL 0
  | .tbz .W32 _ _ _ _ | .b _ | .moveWide .W64 .MOVN _ _ _ | .moveWide .W64 .MOVZ _ _ _ | .ret .lr => true
  | .addSubShift .W64 .SUBS _ _ _ .LSL 0 | .bCond .CS _ | .cbz .W64 false _ _ | .cbz .W64 true _ _ | .bCond .NE _ | .bCond .CC _
  | .addSubImm .W64 .SUBS _ _ _ false | .addSubShift .W64 .SUB _ _ _ .LSL 0 => true
  | _ => false

structure Trace where
  before : List Observation
  records : List StreamFree.ARM64.Record
  afterCall : List Observation

def Trace.cost (tr : Trace) : Nat :=
  tr.before.length + (tr.records.map StreamFree.ARM64.Record.cost).sum + tr.afterCall.length

def Traced (b : Word) (s t : State) (q : Request) (tr : Trace) :=
  ∃ u v, Segment b s (entry b s q) u ∧
    (if matched q then
      tr.before = StreamKill.ARM64.entry (b-3984) u q.kill ∧
      tr.afterCall = StreamKill.ARM64.exitPath (b-3984) u ∧
      StreamKill.ARM64.Traced (b-3984) u v q.kill tr.records
    else if finish q then
      StreamRemoteFin.ARM64.Run (b-71024) u v q.fin ∧ tr = ⟨StreamRemoteFin.ARM64.events (b-71024) u q.fin,[],[]⟩
    else u = v ∧ tr = ⟨[],[],[]⟩) ∧
    Segment b v (resume b q ++ exitPath b s) t

def PublicTraceClaim : Prop := ∀ b s t q,
  CallBoundary b s q → CallBoundary b t q →
  ptr s = ptr t → arg s = arg t → s.sp = t.sp → actions s = actions t →
  ∃ x y records, Run b s x q ∧ Run b t y q ∧
    entry b s q = entry b t q ∧ exitPath b s = exitPath b t ∧
    Traced b s x q records ∧ Traced b t y q records

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q →
    ∃ t, Run b s t q ∧ post b s t q

def ReferenceClaim : Prop :=
  Results (fun b s t q => ptr t = 0 ∧ Outcome q ∧ t.mem = result b s q)
def ABIClaim : Prop :=
  Results (fun _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _b s t q => Footprint s t q ∧
    Discv5.Baseline.Equal StreamKill.ARM64.requirements ∧ Discv5.Baseline.Equal StreamRemoteFin.ARM64.requirements)
def TerminationClaim : Prop :=
  Results (fun b s t q => (∀ u, Run b s u q → u = t) ∧
    ∃ records, Traced b s t q records ∧
      (entry b s q).length + records.cost + (resume b q).length + (exitPath b s).length ≤
        2100 + 942*q.kill.reset.nodes.length)
def DisclosureClaim : Prop :=
  Results (fun b s t q => ptr t = 0 ∧ t.mem = result b s q)
def EffectsClaim : Prop :=
  Results (fun b s t q => Preserved s t ∧ t.mem = result b s q)

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧ StreamKill.ARM64.requirements.timing ∧ StreamRemoteFin.ARM64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.MuxEndFrame.ARM64
