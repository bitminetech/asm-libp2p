import Models.ShellDropX86_64WindowsTrace
namespace Libp2p.ShellDrop.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

open ShellConnEvent

def Out (s : Cpu) (q : Request) (t : Cpu) :=
  t.regs.rax = status q ∧ FinalMemory s q t.mem

def Footprint (s : Cpu) (q : Request) (t : Cpu) :=
  ∀ p, ¬owned s q p → t.mem.read p = s.mem.read p

abbrev Post := Word → Cpu → Request → Cpu → Nat → Prop

def Results (post : Post) : Prop :=
  ∀ r b s l q, Boundary r b s l q →
    ∃ x, Single r b s (checkTrace b s) x ∧
      if Fits q then
        released l q = [l.socket] ∧ remaining l q = none ∧
        ∃ u, Single r b x (takeTrace b s q) u ∧ CloseReady r b l u ∧
          ∀ v, Reply u v → ∃ t, Single r b v (doneTrace b s) t ∧
            post b s q t ((checkTrace b s).length + (takeTrace b s q).length + 1 +
              (doneTrace b s).length)
      else
        released l q = [] ∧ remaining l q = some l ∧
        ∃ t, Single r b x (denyTrace b s) t ∧
          post b s q t ((checkTrace b s).length + (denyTrace b s).length)

def ReferenceClaim := Results (fun _ s q t _ => Out s q t)
def ABIClaim := Results (fun _ s _ t _ => Preserved s t)
def MemoryClaim := Results (fun _ s q t _ => Footprint s q t)
def TerminationClaim := Results (fun _ _ _ _ count => count ≤ 31)
def EffectsClaim := Results (fun _ s q t _ => Preserved s t ∧ Out s q t ∧ Footprint s q t)

def PublicTraceClaim : Prop :=
  Results (fun b s q _ _ =>
    ∀ (y : Cpu) (p : Request), y.regs.rsp = s.regs.rsp → entry y = entry s → events y = events s →
      errorPtr y = errorPtr s → SameLayout p q →
      (Fits p ↔ Fits q) ∧ checkTrace b y = checkTrace b s ∧ takeTrace b y p = takeTrace b s q ∧
        denyTrace b y = denyTrace b s ∧ doneTrace b y = doneTrace b s)

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .bin .add _ _ _ | .bin .sub _ _ _ | .bin .test _ _ _ | .bin .xor _ _ _
  | .bin .cmp _ _ _ | .un .neg _ _ | .movx .sign .q .d _ _
  | .mov _ _ _ | .lea _ _ _ | .call (.rel _) | .jcc .b _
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

end Libp2p.ShellDrop.X86_64.Windows
