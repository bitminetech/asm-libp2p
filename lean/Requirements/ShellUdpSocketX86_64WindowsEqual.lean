import Requirements.ShellNonblockX86_64Equal
import Requirements.ShellNoConnresetX86_64Equal
import Models.ShellUdpSocketX86_64WindowsTrace
namespace Libp2p.ShellUdpSocket.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def Output (s t : Cpu) (answer : Outcome) :=
  t.regs.rax = 0 ∧ t.mem.readSize .q (context s) = answer.result ∧
  match answer.owner with
  | .none => ∃ err, answer = failed err
  | .caller fd => fd ≠ invalid ∧ answer = ready fd

def Footprint (s t : Cpu) :=
  ∀ x, ¬owned s x → t.mem.read x = s.mem.read x

abbrev Post := Word → Cpu → Cpu → Outcome → Nat → Prop

def Single (r : Rights) (b : Word) (x : Cpu) (trace : List Observation) (u : Cpu) :=
  Segment r b x trace u ∧ ∀ w, Segment r b x trace w → w = u

def Conclude (r : Rights) (b : Word) (s : Cpu) (post : Post) (x : Cpu) (answer : Outcome) (n : Nat) : Prop :=
  ∃ t, Single r b x (exitTrace b s) t ∧ post b s t answer (n + (exitTrace b s).length)

def Recover (r : Rights) (b : Word) (s : Cpu) (post : Post) (v : Cpu) (handle : Option Word) (err : Code) (n : Nat) : Prop :=
  Native r (errorPC b) (errorRet b) v ∧
  ∀ y, ErrorReply v y err →
    match handle with
    | none => captured none err = Next.done (failed err) ∧
        ∃ z, Single r b y (abandonTrace b s) z ∧
          Conclude r b s post z (failed err) (n + 1 + (abandonTrace b s).length)
    | some fd => captured (some fd) err = .close fd err ∧
        ∃ z, Single r b y (releaseTrace b s) z ∧ CloseReady r b z fd ∧
          ∀ t, Reply z t → closed err = Next.done (failed err) ∧
            Conclude r b s post t (failed err) (n + 1 + (releaseTrace b s).length + 1)

def Suppressed (r : Rights) (b : Word) (s : Cpu) (post : Post) (x : Cpu) (fd : Word) (n : Nat) : Prop :=
  ∃ z, Single r b x (ignoreTrace b s) z ∧ Conclude r b s post z (ready fd) (n + (ignoreTrace b s).length)

def Suppress (r : Rights) (b : Word) (s : Cpu) (post : Post) (x : Cpu) (fd : Word) (n : Nat) : Prop :=
  ShellNoConnreset.X86_64.Boundary r (ResetPC b) x ∧ ShellNoConnreset.X86_64.initial x = fd ∧
  ∃ u, ShellNoConnreset.X86_64.Segment r (ResetPC b) x (ShellNoConnreset.X86_64.before (ResetPC b) x) u ∧
    ShellNoConnreset.X86_64.Ready r (ResetPC b) u (ShellNoConnreset.request fd) ∧
    (∀ y, ShellNoConnreset.X86_64.Segment r (ResetPC b) x (ShellNoConnreset.X86_64.before (ResetPC b) x) y → y = u) ∧
    ∀ v rc err mode last, ShellNoConnreset.X86_64.Reply u v rc err true mode last →
      ∃ t, ShellNoConnreset.X86_64.Segment r (ResetPC b) v (ShellNoConnreset.X86_64.after (ResetPC b) x rc) t ∧
        ShellNoConnreset.X86_64.Preserved x t ∧ ShellNoConnreset.X86_64.Output t true mode last rc err ∧
        ShellNoConnreset.X86_64.Footprint x t ∧ ShellNoConnreset.X86_64.Bound r (ResetPC b) x v t rc ∧
        Suppressed r b s post t fd (n + ((ShellNoConnreset.X86_64.before (ResetPC b) x).length + 1 +
          (ShellNoConnreset.X86_64.after (ResetPC b) x rc).length))

def Configured (r : Rights) (b : Word) (s : Cpu) (post : Post) (x : Cpu) (fd : Word) (last : Option Code) (n : Nat) : Prop :=
  match last with
  | none => configured fd none = Next.done (ready fd) ∧
      ∃ z, Single r b x (acceptTrace b s) z ∧
        Suppress r b s post z fd (n + (acceptTrace b s).length)
  | some err => configured fd (some err) = Next.lookup (some fd) err ∧
      ∃ z, Single r b x (denyTrace b s) z ∧
        Recover r b s post z (some fd) err (n + (denyTrace b s).length)

def Configure (r : Rights) (b : Word) (s : Cpu) (post : Post) (x : Cpu) (fd : Word) (n : Nat) : Prop :=
  ShellNonblock.X86_64.Boundary r (SetupPC b) x ∧ ShellNonblock.X86_64.initial x = fd ∧
  ∃ u, ShellNonblock.X86_64.Segment r (SetupPC b) x (ShellNonblock.X86_64.before (SetupPC b) x) u ∧
    ShellNonblock.X86_64.Ready r (SetupPC b) u (ShellNonblock.request fd) ∧
    (∀ y, ShellNonblock.X86_64.Segment r (SetupPC b) x (ShellNonblock.X86_64.before (SetupPC b) x) y → y = u) ∧
    ∀ v rc err mode last, ShellNonblock.X86_64.Reply u v rc err false mode last →
      ∃ t, ShellNonblock.X86_64.Segment r (SetupPC b) v (ShellNonblock.X86_64.after (SetupPC b) x rc) t ∧
        ShellNonblock.X86_64.Preserved x t ∧ ShellNonblock.X86_64.Output t false mode last rc err ∧
        ShellNonblock.X86_64.Footprint x t ∧ ShellNonblock.X86_64.Bound r (SetupPC b) x v t rc ∧
        Configured r b s post t fd (winsock rc err).error (n + ((ShellNonblock.X86_64.before (SetupPC b) x).length + 1 +
          (ShellNonblock.X86_64.after (SetupPC b) x rc).length))

def Results (post : Post) : Prop :=
  ∀ r b s, Boundary r b s →
    ∃ u, Single r b s (launchTrace b s) u ∧ SocketReady r b u (request .windows (family s)) ∧
    ∀ v err, Reply u v →
      if returned v = invalid then
        opened (returned v) err = Next.lookup none err ∧
        ∃ z, Single r b v (rejectTrace b s) z ∧
          Recover r b s post z none err ((launchTrace b s).length + 1 + (rejectTrace b s).length)
      else
        opened (returned v) err = .configure (returned v) ∧
        ∃ z, Single r b v (admitTrace b s) z ∧
          Configure r b s post z (returned v) ((launchTrace b s).length + 1 + (admitTrace b s).length)

def ReferenceClaim := Results (fun _ s t a _ => Output s t a)
def ABIClaim := Results (fun _ s t _ _ => Preserved s t)
def MemoryClaim := Results (fun _ s t _ _ => Footprint s t)
def TerminationClaim := Results (fun _ _ _ _ count => count ≤ 80)
def EffectsClaim := Results (fun _ s t a _ => Preserved s t ∧ Output s t a ∧ Footprint s t)

def PublicTraceClaim : Prop :=
  Results (fun b s _ _ _ =>
    ∀ y : Cpu, y.regs.rsp = s.regs.rsp → context y = context s → family y = family s →
      (request .windows (family s)) = (request .windows (family y)) ∧
      (launchTrace b s) = (launchTrace b y) ∧
      (rejectTrace b s) = (rejectTrace b y) ∧
      (admitTrace b s) = (admitTrace b y) ∧
      (denyTrace b s) = (denyTrace b y) ∧
      (acceptTrace b s) = (acceptTrace b y) ∧
      (abandonTrace b s) = (abandonTrace b y) ∧
      (releaseTrace b s) = (releaseTrace b y) ∧
      (exitTrace b s) = (exitTrace b y) ∧
      (ignoreTrace b s) = (ignoreTrace b y)) ∧
  ShellNonblock.X86_64.requirements.publicTrace ∧
  ShellNoConnreset.X86_64.requirements.publicTrace

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .bin .add _ _ _ | .bin .sub _ _ _ | .bin .test _ _ _ | .bin .xor _ _ _
  | .bin .cmp _ _ _ | .un .neg _ _ | .movx .sign .q .d _ _
  | .mov _ _ _ | .lea _ _ _ | .call (.rel _) | .jcc .ne _ | .jcc .e _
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
  timing := instructions.all timingSafe = true ∧ PublicTraceClaim ∧ ShellNonblock.X86_64.requirements.timing ∧ ShellNoConnreset.X86_64.requirements.timing
  effects := EffectsClaim

end Libp2p.ShellUdpSocket.X86_64.Windows
