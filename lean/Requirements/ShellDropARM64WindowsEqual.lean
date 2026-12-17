import Models.ShellDropARM64WindowsTrace
namespace Libp2p.ShellDrop.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

open ShellConnEvent

def Out (s : State) (q : Request) (t : State) :=
  t.readReg64 .x0 = status q ∧ FinalMemory s q t.mem

def Footprint (s : State) (q : Request) (t : State) :=
  ∀ p, ¬owned s q p → t.mem.cells p = s.mem.cells p

abbrev Post := Word → State → Request → State → Nat → Prop

def Results (post : Post) : Prop :=
  ∀ b s l q, Boundary b s l q →
    ∃ x, Single b s (checkTrace b s) x ∧
      if Fits q then
        released l q = [l.socket] ∧ remaining l q = none ∧
        ∃ u, Single b x (takeTrace b s q) u ∧ CloseReady b l u ∧
          ∀ v, Reply u v → ∃ t, Single b v (doneTrace b s) t ∧
            post b s q t ((checkTrace b s).length + (takeTrace b s q).length + 1 +
              (doneTrace b s).length)
      else
        released l q = [] ∧ remaining l q = some l ∧
        ∃ t, Single b x (denyTrace b s) t ∧
          post b s q t ((checkTrace b s).length + (denyTrace b s).length)

def ReferenceClaim := Results (fun _ s q t _ => Out s q t)
def ABIClaim := Results (fun _ s _ t _ => Preserved s t)
def MemoryClaim := Results (fun _ s q t _ => Footprint s q t)
def TerminationClaim := Results (fun _ _ _ _ count => count ≤ 32)
def EffectsClaim := Results (fun _ s q t _ => Preserved s t ∧ Out s q t ∧ Footprint s q t)

def PublicTraceClaim : Prop :=
  Results (fun b s q _ _ =>
    ∀ (y : State) (p : Request), y.sp = s.sp → entry y = entry s → events y = events s →
      errorPtr y = errorPtr s → SameLayout p q →
      (Fits p ↔ Fits q) ∧ checkTrace b y = checkTrace b s ∧ takeTrace b y p = takeTrace b s q ∧
        denyTrace b y = denyTrace b s ∧ doneTrace b y = doneTrace b s)

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ | .str .X64 _ _
  | .addSubImm .W64 _ _ _ _ _ | .logicalShift _ .ORR _ _ _ .LSL 0
  | .addSubShift .W64 _ _ _ _ .LSL 0 | .moveWide .W64 .MOVN _ _ _ | .moveWide .W64 .MOVZ _ _ _
  | .bCond .CC _ | .system false 0 | .ldr .W64 .X64 false _ _ | .ldr .W32 .W32 false _ _
  | .bitfield .W64 .SBFM _ _ 0 31 | .bl _ | .b _ | .ret .lr => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := ReferenceClaim ∧ MemoryClaim
  timing := instructions.all timingSafe = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ShellDrop.ARM64.Windows
