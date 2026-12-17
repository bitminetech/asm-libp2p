import Models.ShellClockARM64WindowsTrace
namespace Libp2p.ShellClock.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


def Output (s : State) (x : Tick) (t : State) :=
  t.mem.read64 (entry s+40) = x.micros ∧ t.mem.read64 (entry s) = x.now ∧
  t.mem.read64 (entry s+48) = x.epoch ∧
  ∀ j : Fin 32, t.mem.read8 (entry s+8+word j.val) = x.random j

def Out (s : State) (q : Samples) (t : State) :=
  t.readReg64 .x0 = status (windowsTick q) ∧
    ∀ x, windowsTick q = some x → Output s x t

def Footprint (s t : State) :=
  ∀ p, ¬owned s p → t.mem.cells p = s.mem.cells p

abbrev Post := Word → State → Samples → State → Nat → Prop

def Results (post : Post) : Prop :=
  ∀ b s q, Boundary b s →
    CounterRange q.sec q.nano →
    ∃ u0, Single b s (go0Trace b s) u0 ∧ Ready b s u0 0 ∧
      ∀ v0, Reply s u0 v0 q 0 →
        if ¬LowZero q.first then
          ∃ u1, Single b v0 (go1Trace b s) u1 ∧ Ready b s u1 1 ∧
            ∀ v1, Reply s u1 v1 q 1 →
              if ¬LowZero q.second then
                ∃ u2, Single b v1 (go2Trace b s) u2 ∧ Ready b s u2 2 ∧
                  ∀ v2, Reply s u2 v2 q 2 →
                    ∃ u3, Single b v2 (go3Trace b s) u3 ∧ Ready b s u3 3 ∧
                      ∀ v3, Reply s u3 v3 q 3 →
                        if LowZero q.entropy then
                          ∃ t, Single b v3 (okTrace b s) t ∧
                            post b s q t ((go0Trace b s).length + 1 + (go1Trace b s).length + 1 + (go2Trace b s).length + 1 + (go3Trace b s).length + 1 + (okTrace b s).length)
                        else
                          ∃ t, Single b v3 (err3Trace b s) t ∧
                            post b s q t ((go0Trace b s).length + 1 + (go1Trace b s).length + 1 + (go2Trace b s).length + 1 + (go3Trace b s).length + 1 + (err3Trace b s).length)
              else
                ∃ t, Single b v1 (err1Trace b s) t ∧
                  post b s q t ((go0Trace b s).length + 1 + (go1Trace b s).length + 1 + (err1Trace b s).length)
        else
          ∃ t, Single b v0 (err0Trace b s) t ∧
            post b s q t ((go0Trace b s).length + 1 + (err0Trace b s).length)

def ReferenceClaim := Results (fun _ s q t _ => Out s q t)
def ABIClaim := Results (fun _ s _ t _ => Preserved s t)
def MemoryClaim := Results (fun _ s _ t _ => Footprint s t)
def TerminationClaim := Results (fun _ _ _ _ count => count ≤ 52)
def EffectsClaim := Results (fun _ s q t _ => Preserved s t ∧ Out s q t ∧ Footprint s t)

/-- Only clock values, OS statuses, pointers and the choice of platform are public.
    Entropy bytes never feed instruction operands, call selection or addresses. -/
def PublicTraceClaim : Prop :=
  Results (fun b s q _ _ =>
    ∀ (y : State) (bytes : Fin 32 → BitVec 8), y.sp = s.sp → entry y = entry s →
      status (windowsTick {q with bytes := bytes}) = status (windowsTick q) ∧
      go0Trace b y = go0Trace b s ∧
      err0Trace b y = err0Trace b s ∧
      go1Trace b y = go1Trace b s ∧
      err1Trace b y = err1Trace b s ∧
      go2Trace b y = go2Trace b s ∧
      go3Trace b y = go3Trace b s ∧
      err3Trace b y = err3Trace b s ∧
      okTrace b y = okTrace b s)

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ | .str .X64 _ _
  | .addSubImm .W64 _ _ _ _ _ | .logicalShift _ .ORR _ _ _ .LSL 0
  | .addSubShift .W64 _ _ _ _ .LSL 0
  | .cbz _ _ _ _ | .system false 0 | .moveWide _ _ _ _ _
  | .dataProc2 .W64 .UDIV _ _ _ | .dataProc3 .W64 _ _ _ _ _ | .ldr .W64 .X64 false _ _ | .ldr .W32 .W32 false _ _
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

end Libp2p.ShellClock.ARM64.Windows
