import Models.GSIDontWantARM64Contract

namespace Libp2p.GSIDontWant.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
open scoped Classical

def timingSafe : Instr → Bool
  | .stp .W64 _ _ (.Offset .sp _) | .stp .W64 _ _ (.PreIndex .sp _)
  | .ldp .W64 false _ _ (.PostIndex .sp _) | .bl _
  | .logicalImm .W64 .AND _ _ _
  | .bCond .CC _ | .cbz .W64 true _ _
  | .addSubImm .W64 .SUBS .xzr _ _ false | .logicalShift .W64 .AND _ _ _ .LSL 0 => true
  | i => HeapAlloc.ARM64.timingSafe i

def budget : Block → Nat
  | .code _ _ path => path.length
  | .transmit x => 1000000 + 8 * (GSSendIds.payload x.packet).length

noncomputable def report (b : Word) (s u : State) : Block → List Observation
  | .code cur cell path => path.map (event b s cur cell)
  | .transmit x => GSSendIds.ARM64.events (b-65664) u x.packet

def Observed (b : Word) (s t v : State) : List Block → List (List Observation) → Prop
  | [], records => t = v ∧ records = []
  | k::ks, records => ∃ u rest, Piece b s t u k ∧ records = report b s t k :: rest ∧
      Observed b s u v ks rest

def PublicTraceClaim : Prop := ∀ b s t q, CallBoundary b s q → CallBoundary b t q →
  ptr s = ptr t → arg s = arg t → s.sp = t.sp →
  ∃ x y records, Run b s x q ∧ Run b t y q ∧
    Observed b s s x (route q) records ∧ Observed b t t y (route q) records

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q → ∃ t, Run b s t q ∧ post b s t q

def ReferenceClaim : Prop :=
  Results (fun b s t q => ptr t = 0 ∧ t.mem = result b s q ∧ Outcome q)
def ABIClaim : Prop :=
  Results (fun _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _b s t q => Footprint s t q ∧
    Discv5.Baseline.Equal GSSendIds.ARM64.requirements)
def TerminationClaim : Prop :=
  Results (fun b s t q =>
    (∀ u, Run b s u q → u = t) ∧
    ∃ records, Observed b s s t (route q) records ∧
      (records.map List.length).sum ≤ (route q |>.map budget).sum)
def DisclosureClaim : Prop := ReferenceClaim
def EffectsClaim : Prop :=
  Results (fun b s t q => Preserved s t ∧ ptr t = 0 ∧ t.mem = result b s q ∧ Outcome q)

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧ GSSendIds.ARM64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.GSIDontWant.ARM64
