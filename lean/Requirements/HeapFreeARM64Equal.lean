import Models.HeapFreeARM64Path

namespace Libp2p.HeapFree.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)


def result (s : State) (q : Request) := expected Memory.write64 (ptr s) q s.mem

def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .str .X64 _ (.Offset _ _)
  | .addSubShift .W64 .ADD _ _ _ .LSL 3 | .logicalShift .W64 .EOR _ _ _ .LSL 0
  | .cbz .W64 false _ _ | .condSelect .W64 .CSEL _ _ _ .CC
  | .bCond .NE _ | .bCond .EQ _ | .b _
  | .addSubShift .W64 .SUBS _ _ _ .LSL 0 | .addSubShift .W64 .SUB _ _ _ .LSL 0
  | .addSubShift .W64 .ADD _ _ _ .LSL 0 | .addSubImm .W64 .ADDS _ _ _ false
  | .addSubImm .W64 .ADD _ _ _ false | .addSubImm .W64 .SUB _ _ _ false
  | .dataProc2 .W64 .LSLV _ _ _ | .moveWide .W64 .MOVZ _ _ _ | .moveWide .W64 .MOVN _ _ _ | .ret .lr => true
  | _ => false

def PublicTraceClaim : Prop := ∀ base s t q,
  CallBoundary base s q → CallBoundary base t q →
  ptr s = ptr t → arg s = arg t →
  ∃ left right, Run base s left q ∧ Run base t right q ∧ events base s q = events base t q

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q →
    ∃ t, Run b s t q ∧ post b s t q

def ReferenceClaim : Prop :=
  Results (fun _b s t q => ptr t = 0 ∧ t.mem = result s q ∧ Outcome q)
def ABIClaim : Prop :=
  Results (fun _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun b s t q => Footprint s t q ∧ Safe s q (events b s q))
def TerminationClaim : Prop :=
  Results (fun b s t q => (events b s q).length ≤ 922 ∧ (reference q).length ≤ 108 ∧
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
  timing := instructions.all timingSafe = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.HeapFree.ARM64
