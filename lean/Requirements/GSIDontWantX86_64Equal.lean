import Models.GSIDontWantX86_64Contract

namespace Libp2p.GSIDontWant.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)
open scoped Classical

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .call (.rel _) | .bin .and .q _ _ | .jcc .b _ => true
  | _ => HeapAlloc.X86_64.timingSafe i

def budget : Block → Nat
  | .code _ _ path => path.length
  | .transmit x => 1000000 + 8 * (GSSendIds.payload x.packet).length

noncomputable def report (b : Word) (s u : Cpu) : Block → List Observation
  | .code cur cell path => path.map (event b s cur cell)
  | .transmit x => GSSendIds.X86_64.events (b-73680) u x.packet

def Observed (r : Rights) (b : Word) (s t v : Cpu) : List Block → List (List Observation) → Prop
  | [], records => t = v ∧ records = []
  | k::ks, records => ∃ u rest, Piece r b s t u k ∧ records = report b s t k :: rest ∧
      Observed r b s u v ks rest

def PublicTraceClaim : Prop := ∀ r b s t q, Boundary r b s q → Boundary r b t q →
  ptr s = ptr t → arg s = arg t → s.regs.rsp = t.regs.rsp →
  ∃ x y records, Run r b s x q ∧ Run r b t y q ∧
    Observed r b s s x (route q) records ∧ Observed r b t t y (route q) records

def Results (post : Rights → Word → Cpu → Cpu → Request → Prop) : Prop :=
  ∀ r b s q, Boundary r b s q → ∃ t, Run r b s t q ∧ post r b s t q

def ReferenceClaim : Prop :=
  Results (fun _r b s t q => t.regs.rax = 0 ∧ t.mem = result b s q ∧ Outcome q)
def ABIClaim : Prop :=
  Results (fun _r _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _r _b s t q => Footprint s t q ∧
    Discv5.Baseline.Equal GSSendIds.X86_64.requirements)
def TerminationClaim : Prop :=
  Results (fun r b s t q =>
    (∀ u, Run r b s u q → u = t) ∧
    ∃ records, Observed r b s s t (route q) records ∧
      (records.map List.length).sum ≤ (route q |>.map budget).sum)
def DisclosureClaim : Prop := ReferenceClaim
def EffectsClaim : Prop :=
  Results (fun _r b s t q => Preserved s t ∧ t.regs.rax = 0 ∧ t.mem = result b s q ∧ Outcome q)

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧ GSSendIds.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.GSIDontWant.X86_64
