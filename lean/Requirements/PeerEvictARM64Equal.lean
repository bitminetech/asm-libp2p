import Models.PeerEvictARM64Contract

namespace Libp2p.PeerEvict.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)

def Readable (s : State) (q : Request) (p : Word) : Prop :=
  Contains (frame s) 16 p ∨ Contains (s.readReg64 .x0) 16 p ∨
    ∃ i < q.count, Contains (peer (s.readReg64 .x2) i) 184 p

def Safe (b : Word) (s : State) (q : Request) : Prop :=
  ∀ o ∈ events b s q, ∀ p n,
    (Access.read p n ∈ o.2 → ∀ j : Fin n, Readable s q (p + BitVec.ofNat 64 j.val)) ∧
    (Access.write p n ∈ o.2 → ∀ j : Fin n, changed s q (p + BitVec.ofNat 64 j.val))

def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .str .X64 _ (.Offset _ _)
  | .addSubShift .W64 .ADD _ _ _ .LSL 3 | .logicalShift .W64 .ORR _ _ _ .LSL 0
  | .cbz .W64 false _ _ | .ldr .W32 .W32 false _ (.Offset _ _)
  | .bCond .NE _ | .bCond .HI _ | .b _
  | .addSubShift .W64 .SUBS _ _ _ .LSL 0 | .addSubImm .W32 .SUBS _ _ _ false
  | .addSubImm .W64 .ADD _ _ _ false | .addSubImm .W64 .SUB _ _ _ false
  | .dataProc3 .W64 .MADD _ _ _ _ | .moveWide .W64 .MOVZ _ _ _ | .moveWide .W64 .MOVN _ _ _ | .ret .lr
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ | .bl _ => true
  | _ => false

def PublicTraceClaim : Prop := ∀ base s t q,
  CallBoundary base s q → CallBoundary base t q →
  s.readReg64 .x0 = t.readReg64 .x0 → s.readReg64 .x1 = t.readReg64 .x1 →
  s.readReg64 .x2 = t.readReg64 .x2 →
  s.readReg64 .x3 = t.readReg64 .x3 → s.sp = t.sp →
  ∃ left right, Run base s left q ∧ Run base t right q ∧ events base s q = events base t q

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q →
    ∃ t, Run b s t q ∧ post b s t q

def ReferenceClaim : Prop :=
  Results (fun _b s t q => t.readReg64 .x0 = 0#64 ∧ t.mem.read64 (s.readReg64 .x3) = result q ∧ Best q 0 (selected q) ∧ t.mem = expected s q)
def ABIClaim : Prop :=
  Results (fun _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun b s t q => Footprint s t q ∧ Safe b s q)
def TerminationClaim : Prop :=
  Results (fun b s t q => (events b s q).length ≤ 13*q.count + 6*q.row.count + 32 ∧ ∀ u, Run b s u q → u = t)
def DisclosureClaim : Prop :=
  Results (fun _b s t q => t.readReg64 .x0 = 0#64 ∧ t.mem.read64 (s.readReg64 .x3) = result q ∧ t.mem = expected s q)
def EffectsClaim : Prop :=
  Results (fun _b s t q => Preserved s t ∧ t.mem = expected s q)

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
  reference := ReferenceClaim
  abi := ABIClaim ∧ Discv5.Baseline.Equal PeerRelease.ARM64.requirements
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.PeerEvict.ARM64
