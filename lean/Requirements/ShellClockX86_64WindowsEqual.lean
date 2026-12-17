import Models.ShellClockX86_64WindowsTrace
namespace Libp2p.ShellClock.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


def Output (s : Cpu) (x : Tick) (t : Cpu) :=
  t.mem.readSize .q (entry s+40) = x.micros ∧ t.mem.readSize .q (entry s) = x.now ∧
  t.mem.readSize .q (entry s+48) = x.epoch ∧
  ∀ j : Fin 32, t.mem.read (entry s+8+word j.val) = x.random j

def Out (s : Cpu) (q : Samples) (t : Cpu) :=
  t.regs.rax = status (windowsTick q) ∧
    ∀ x, windowsTick q = some x → Output s x t

def Footprint (s t : Cpu) :=
  ∀ p, ¬owned s p → t.mem.read p = s.mem.read p

abbrev Post := Word → Cpu → Samples → Cpu → Nat → Prop

def Results (post : Post) : Prop :=
  ∀ r b s q, Boundary r b s →
    CounterRange q.sec q.nano →
    ∃ u0, Single r b s (go0Trace b s) u0 ∧ Ready r b s u0 0 ∧
      ∀ v0, Reply s u0 v0 q 0 →
        if ¬LowZero q.first then
          ∃ u1, Single r b v0 (go1Trace b s) u1 ∧ Ready r b s u1 1 ∧
            ∀ v1, Reply s u1 v1 q 1 →
              if ¬LowZero q.second then
                ∃ u2, Single r b v1 (go2Trace b s) u2 ∧ Ready r b s u2 2 ∧
                  ∀ v2, Reply s u2 v2 q 2 →
                    ∃ u3, Single r b v2 (go3Trace b s) u3 ∧ Ready r b s u3 3 ∧
                      ∀ v3, Reply s u3 v3 q 3 →
                        if LowZero q.entropy then
                          ∃ t, Single r b v3 (okTrace b s) t ∧
                            post b s q t ((go0Trace b s).length + 1 + (go1Trace b s).length + 1 + (go2Trace b s).length + 1 + (go3Trace b s).length + 1 + (okTrace b s).length)
                        else
                          ∃ t, Single r b v3 (err3Trace b s) t ∧
                            post b s q t ((go0Trace b s).length + 1 + (go1Trace b s).length + 1 + (go2Trace b s).length + 1 + (go3Trace b s).length + 1 + (err3Trace b s).length)
              else
                ∃ t, Single r b v1 (err1Trace b s) t ∧
                  post b s q t ((go0Trace b s).length + 1 + (go1Trace b s).length + 1 + (err1Trace b s).length)
        else
          ∃ t, Single r b v0 (err0Trace b s) t ∧
            post b s q t ((go0Trace b s).length + 1 + (err0Trace b s).length)

def ReferenceClaim := Results (fun _ s q t _ => Out s q t)
def ABIClaim := Results (fun _ s _ t _ => Preserved s t)
def MemoryClaim := Results (fun _ s _ t _ => Footprint s t)
def TerminationClaim := Results (fun _ _ _ _ count => count ≤ 46)
def EffectsClaim := Results (fun _ s q t _ => Preserved s t ∧ Out s q t ∧ Footprint s t)

/-- Only clock values, OS statuses, pointers and the choice of platform are public.
    Entropy bytes never feed instruction operands, call selection or addresses. -/
def PublicTraceClaim : Prop :=
  Results (fun b s q _ _ =>
    ∀ (y : Cpu) (bytes : Fin 32 → BitVec 8), y.regs.rsp = s.regs.rsp → entry y = entry s →
      status (windowsTick {q with bytes := bytes}) = status (windowsTick q) ∧
      go0Trace b y = go0Trace b s ∧
      err0Trace b y = err0Trace b s ∧
      go1Trace b y = go1Trace b s ∧
      err1Trace b y = err1Trace b s ∧
      go2Trace b y = go2Trace b s ∧
      go3Trace b y = go3Trace b s ∧
      err3Trace b y = err3Trace b s ∧
      okTrace b y = okTrace b s)

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .bin .add _ _ _ | .bin .sub _ _ _ | .bin .test _ _ _ | .bin .xor _ _ _
  | .bin .cmp _ _ _ | .un .neg _ _ | .movx .sign .q .d _ _
  | .mov _ _ _ | .lea _ _ _ | .call (.rel _) | .jcc .ne _ | .jcc .e _ | .muldiv .div .q _ | .muldiv .mul .q _
  | .jmp (.rel _) | .ret => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := ReferenceClaim ∧ MemoryClaim
  timing := instructions.all timingSafe = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ShellClock.X86_64.Windows
