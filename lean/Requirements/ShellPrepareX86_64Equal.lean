import Requirements.ShellFcntlX86_64Equal
import Models.ShellPrepareX86_64Trace
namespace Libp2p.ShellPrepare.X86_64
open X86
open PeerRelease.X86_64 (Rights)

def Output (s t : Cpu) (answer : Result) :=
  t.regs.rax = 0 ∧ t.mem.readSize .q (output s) = answer.value

def Footprint (s t : Cpu) :=
  ∀ x, ¬owned s x → t.mem.read x = s.mem.read x

abbrev Post := Word → Cpu → Cpu → Result → Nat → Prop

def Single (r : Rights) (b : Word) (x : Cpu) (trace : List VarintPut.X86_64.Observation) (u : Cpu) :=
  Segment r b x trace u ∧ ∀ w, Segment r b x trace w → w = u

def cost (b : Word) (s : Cpu) (first : Bool) :=
  (leading b s first).length + (childBefore (child b) s first).length + 1 +
  (childAfter (child b) s).length

inductive Runs (r : Rights) (b : Word) (s : Cpu) (post : Post) :
    Cpu → Options → Option Code → Conversation → Stage → Nat → Prop
  | control {x u v : Cpu} {old : Options} {first : Bool} {k : Code → Code → Conversation} {n : Nat}
      (lead : Single r b x (leading b s first) u)
      (entry : ShellFcntl.X86_64.Boundary r (child b) u)
      (op : ShellFcntl.X86_64.initial u = setter (fd s) first)
      (start : ShellFcntl.X86_64.Segment r (child b) u (childBefore (child b) s first) v)
      (ready : ShellFcntl.X86_64.Ready r (child b) v (setter (fd s) first))
      (unique : ∀ z, ShellFcntl.X86_64.Segment r (child b) u (childBefore (child b) s first) z → z = v)
      (continueWith : ∀ w rc err mode last,
        ShellFcntl.X86_64.Reply v w rc err (setter (fd s) first) old.descriptor mode last →
        ∃ y, ShellFcntl.X86_64.Segment r (child b) w (childAfter (child b) s) y ∧
          (∀ z, ShellFcntl.X86_64.Segment r (child b) w (childAfter (child b) s) z → z = y) ∧
          ShellFcntl.X86_64.Preserved u y ∧ ShellFcntl.X86_64.Output u y old.descriptor mode last rc err ∧ ShellFcntl.X86_64.Footprint u y)
      (next : ∀ w rc err mode last y,
          ShellFcntl.X86_64.Reply v w rc err (setter (fd s) first) old.descriptor mode last →
          ShellFcntl.X86_64.Segment r (child b) w (childAfter (child b) s) y →
          Runs r b s post y {old with descriptor := mode} last (k rc err)
            (if first && rc != 0 then .nonblock else .cloexec) (n + cost b s first)) :
      Runs r b s post x old none (.issue (.control (setter (fd s) first)) k)
        (if first then .nonblock else .cloexec) n
  | option {x u : Cpu} {old : Options} {k : Code → Code → Conversation} {n : Nat}
      (lead : Single r b x (incoming b s) u)
      (ready : Ready r b u (fd s) (requestPtr s))
      (continueWith : ∀ w rc err mode last, Reply u w rc err old.noSigpipe mode last →
        Runs r b s post w {old with noSigpipe := mode} last (k rc err) .noSigpipe
          (n + (incoming b s).length + 1)) :
      Runs r b s post x old none (.issue (.setNoSigpipe (fd s)) k) .cloexec n
  | done {x t : Cpu} {answer : Result} {stage : Stage} {n : Nat}
      (last : Single r b x (suffix b s stage) t)
      (ok : post b s t answer (n + (suffix b s stage).length)) :
      Runs r b s post x answer.options answer.error (.done answer) stage n

def Results (post : Post) : Prop :=
  ∀ r b s prior, Boundary r b s → Runs r b s post s prior none (reference (fd s) prior) .nonblock 0

def ReferenceClaim := Results (fun _ s t a _ => Output s t a)
def ABIClaim := Results (fun _ s t _ _ => Preserved s t)
def MemoryClaim := Results (fun _ s t _ _ => Footprint s t)
def TerminationClaim := Results (fun _ _ _ _ count => count ≤ 61)
def EffectsClaim := Results (fun _ s t a _ => Preserved s t ∧ Output s t a ∧ Footprint s t)

def PublicTraceClaim : Prop :=
  Results (fun b s _ _ _ =>
    ∀ y : Cpu, frame y = frame s → requestPtr y = requestPtr s → output y = output s →
      fd y = fd s → y.regs.rsp = s.regs.rsp → ∀ first stage opts,
      reference (fd s) opts = reference (fd y) opts ∧
      leading b s first = leading b y first ∧
      childBefore (child b) s first = childBefore (child b) y first ∧
      childAfter (child b) s = childAfter (child b) y ∧
      incoming b s = incoming b y ∧ suffix b s stage = suffix b y stage)

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .bin .add _ _ _ | .bin .sub _ _ _ | .bin .test _ _ _ | .bin .xor _ _ _
  | .mov _ _ _ | .lea _ _ _ | .call (.rel _) | .jcc .ne _ | .ret => true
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
  timing := instructions.all timingSafe = true ∧ PublicTraceClaim ∧ ShellFcntl.X86_64.requirements.timing
  effects := EffectsClaim

end Libp2p.ShellPrepare.X86_64
