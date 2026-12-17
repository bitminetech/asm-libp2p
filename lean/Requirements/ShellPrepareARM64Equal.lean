import Requirements.ShellFcntlARM64Equal
import Models.ShellPrepareARM64Trace
namespace Libp2p.ShellPrepare.ARM64
open Arm64

def Output (s t : State) (answer : Result) :=
  t.readReg64 .x0 = 0 ∧ t.mem.read64 (output s) = answer.value

def Footprint (s t : State) :=
  ∀ x, ¬owned s x → t.mem.cells x = s.mem.cells x

abbrev Post := Word → State → State → Result → Nat → Prop

def Single (b : Word) (x : State) (trace : List PeerRelease.ARM64.Observation) (u : State) :=
  Segment b x trace u ∧ ∀ w, Segment b x trace w → w = u

def cost (b : Word) (s : State) (first : Bool) :=
  (leading b s first).length + (childBefore (child b) s first).length + 1 +
  (childAfter (child b) s).length

inductive Runs (b : Word) (s : State) (post : Post) :
    State → Options → Option Code → Conversation → Stage → Nat → Prop
  | control {x u v : State} {old : Options} {first : Bool} {k : Code → Code → Conversation} {n : Nat}
      (lead : Single b x (leading b s first) u)
      (entry : ShellFcntl.ARM64.Boundary (child b) u)
      (op : ShellFcntl.ARM64.initial u = setter (fd s) first)
      (start : ShellFcntl.ARM64.Segment (child b) u (childBefore (child b) s first) v)
      (ready : ShellFcntl.ARM64.Ready (child b) v (setter (fd s) first))
      (unique : ∀ z, ShellFcntl.ARM64.Segment (child b) u (childBefore (child b) s first) z → z = v)
      (continueWith : ∀ w rc err mode last,
        ShellFcntl.ARM64.Reply v w rc err (setter (fd s) first) old.descriptor mode last →
        ∃ y, ShellFcntl.ARM64.Segment (child b) w (childAfter (child b) s) y ∧
          (∀ z, ShellFcntl.ARM64.Segment (child b) w (childAfter (child b) s) z → z = y) ∧
          ShellFcntl.ARM64.Preserved u y ∧ ShellFcntl.ARM64.Output u y old.descriptor mode last rc err ∧ ShellFcntl.ARM64.Footprint u y)
      (next : ∀ w rc err mode last y,
          ShellFcntl.ARM64.Reply v w rc err (setter (fd s) first) old.descriptor mode last →
          ShellFcntl.ARM64.Segment (child b) w (childAfter (child b) s) y →
          Runs b s post y {old with descriptor := mode} last (k rc err)
            (if first && rc != 0 then .nonblock else .cloexec) (n + cost b s first)) :
      Runs b s post x old none (.issue (.control (setter (fd s) first)) k)
        (if first then .nonblock else .cloexec) n
  | option {x u : State} {old : Options} {k : Code → Code → Conversation} {n : Nat}
      (lead : Single b x (incoming b s) u)
      (ready : Ready b u (fd s) (requestPtr s))
      (continueWith : ∀ w rc err mode last, Reply u w rc err old.noSigpipe mode last →
        Runs b s post w {old with noSigpipe := mode} last (k rc err) .noSigpipe
          (n + (incoming b s).length + 1)) :
      Runs b s post x old none (.issue (.setNoSigpipe (fd s)) k) .cloexec n
  | done {x t : State} {answer : Result} {stage : Stage} {n : Nat}
      (last : Single b x (suffix b s stage) t)
      (ok : post b s t answer (n + (suffix b s stage).length)) :
      Runs b s post x answer.options answer.error (.done answer) stage n

def Results (post : Post) : Prop :=
  ∀ b s prior, Boundary b s → Runs b s post s prior none (reference (fd s) prior) .nonblock 0

def ReferenceClaim := Results (fun _ s t a _ => Output s t a)
def ABIClaim := Results (fun _ s t _ _ => Preserved s t)
def MemoryClaim := Results (fun _ s t _ _ => Footprint s t)
def TerminationClaim := Results (fun _ _ _ _ count => count ≤ 63)
def EffectsClaim := Results (fun _ s t a _ => Preserved s t ∧ Output s t a ∧ Footprint s t)

def PublicTraceClaim : Prop :=
  Results (fun b s _ _ _ =>
    ∀ y : State, frame y = frame s → requestPtr y = requestPtr s → output y = output s →
      fd y = fd s → ∀ first stage opts,
      reference (fd s) opts = reference (fd y) opts ∧
      leading b s first = leading b y first ∧
      childBefore (child b) s first = childBefore (child b) y first ∧
      childAfter (child b) s = childAfter (child b) y ∧
      incoming b s = incoming b y ∧ suffix b s stage = suffix b y stage)

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ | .str .X64 _ _
  | .addSubImm _ _ _ _ _ _ | .logicalShift _ .ORR _ _ _ .LSL 0
  | .moveWide _ .MOVZ _ _ _ | .cbz .W64 true _ _
  | .ldr .W64 .X64 false _ _ | .moveWide .W64 .MOVK _ _ _
  | .bl _ | .ret .lr => true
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
  timing := instructions.all timingSafe = true ∧ PublicTraceClaim ∧ ShellFcntl.ARM64.requirements.timing
  effects := EffectsClaim

end Libp2p.ShellPrepare.ARM64
