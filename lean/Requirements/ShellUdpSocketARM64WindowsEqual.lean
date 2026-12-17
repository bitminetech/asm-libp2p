import Requirements.ShellNonblockARM64Equal
import Requirements.ShellNoConnresetARM64Equal
import Models.ShellUdpSocketARM64WindowsTrace
namespace Libp2p.ShellUdpSocket.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def Output (s t : State) (answer : Outcome) :=
  t.readReg64 .x0 = 0 ∧ t.mem.read64 (context s) = answer.result ∧
  match answer.owner with
  | .none => ∃ err, answer = failed err
  | .caller fd => fd ≠ invalid ∧ answer = ready fd

def Footprint (s t : State) :=
  ∀ x, ¬owned s x → t.mem.cells x = s.mem.cells x

abbrev Post := Word → State → State → Outcome → Nat → Prop

def Single (b : Word) (x : State) (trace : List Observation) (u : State) :=
  Segment b x trace u ∧ ∀ w, Segment b x trace w → w = u

def Conclude (b : Word) (s : State) (post : Post) (x : State) (answer : Outcome) (n : Nat) : Prop :=
  ∃ t, Single b x (exitTrace b s) t ∧ post b s t answer (n + (exitTrace b s).length)

def Recover (b : Word) (s : State) (post : Post) (v : State) (handle : Option Word) (err : Code) (n : Nat) : Prop :=
  Native (errorPC b) (errorRet b) v ∧
  ∀ y, ErrorReply v y err →
    match handle with
    | none => captured none err = Next.done (failed err) ∧
        ∃ z, Single b y (abandonTrace b s) z ∧
          Conclude b s post z (failed err) (n + 1 + (abandonTrace b s).length)
    | some fd => captured (some fd) err = .close fd err ∧
        ∃ z, Single b y (releaseTrace b s) z ∧ CloseReady b z fd ∧
          ∀ t, Reply z t → closed err = Next.done (failed err) ∧
            Conclude b s post t (failed err) (n + 1 + (releaseTrace b s).length + 1)

def Suppressed (b : Word) (s : State) (post : Post) (x : State) (fd : Word) (n : Nat) : Prop :=
  ∃ z, Single b x (ignoreTrace b s) z ∧ Conclude b s post z (ready fd) (n + (ignoreTrace b s).length)

def Suppress (b : Word) (s : State) (post : Post) (x : State) (fd : Word) (n : Nat) : Prop :=
  ShellNoConnreset.ARM64.Boundary (ResetPC b) x ∧ ShellNoConnreset.ARM64.initial x = fd ∧
  ∃ u, ShellNoConnreset.ARM64.Segment (ResetPC b) x (ShellNoConnreset.ARM64.before (ResetPC b) x) u ∧
    ShellNoConnreset.ARM64.Ready (ResetPC b) u (ShellNoConnreset.request fd) ∧
    (∀ y, ShellNoConnreset.ARM64.Segment (ResetPC b) x (ShellNoConnreset.ARM64.before (ResetPC b) x) y → y = u) ∧
    ∀ v rc err mode last, ShellNoConnreset.ARM64.Reply u v rc err true mode last →
      ∃ t, ShellNoConnreset.ARM64.Segment (ResetPC b) v (ShellNoConnreset.ARM64.after (ResetPC b) x rc) t ∧
        ShellNoConnreset.ARM64.Preserved x t ∧ ShellNoConnreset.ARM64.Output t true mode last rc err ∧
        ShellNoConnreset.ARM64.Footprint x t ∧ ShellNoConnreset.ARM64.Bound (ResetPC b) x v t rc ∧
        Suppressed b s post t fd (n + ((ShellNoConnreset.ARM64.before (ResetPC b) x).length + 1 +
          (ShellNoConnreset.ARM64.after (ResetPC b) x rc).length))

def Configured (b : Word) (s : State) (post : Post) (x : State) (fd : Word) (last : Option Code) (n : Nat) : Prop :=
  match last with
  | none => configured fd none = Next.done (ready fd) ∧
      ∃ z, Single b x (acceptTrace b s) z ∧
        Suppress b s post z fd (n + (acceptTrace b s).length)
  | some err => configured fd (some err) = Next.lookup (some fd) err ∧
      ∃ z, Single b x (denyTrace b s) z ∧
        Recover b s post z (some fd) err (n + (denyTrace b s).length)

def Configure (b : Word) (s : State) (post : Post) (x : State) (fd : Word) (n : Nat) : Prop :=
  ShellNonblock.ARM64.Boundary (SetupPC b) x ∧ ShellNonblock.ARM64.initial x = fd ∧
  ∃ u, ShellNonblock.ARM64.Segment (SetupPC b) x (ShellNonblock.ARM64.before (SetupPC b) x) u ∧
    ShellNonblock.ARM64.Ready (SetupPC b) u (ShellNonblock.request fd) ∧
    (∀ y, ShellNonblock.ARM64.Segment (SetupPC b) x (ShellNonblock.ARM64.before (SetupPC b) x) y → y = u) ∧
    ∀ v rc err mode last, ShellNonblock.ARM64.Reply u v rc err false mode last →
      ∃ t, ShellNonblock.ARM64.Segment (SetupPC b) v (ShellNonblock.ARM64.after (SetupPC b) x rc) t ∧
        ShellNonblock.ARM64.Preserved x t ∧ ShellNonblock.ARM64.Output t false mode last rc err ∧
        ShellNonblock.ARM64.Footprint x t ∧ ShellNonblock.ARM64.Bound (SetupPC b) x v t rc ∧
        Configured b s post t fd (winsock rc err).error (n + ((ShellNonblock.ARM64.before (SetupPC b) x).length + 1 +
          (ShellNonblock.ARM64.after (SetupPC b) x rc).length))

def Results (post : Post) : Prop :=
  ∀ b s, Boundary b s →
    ∃ u, Single b s (launchTrace b s) u ∧ SocketReady b u (request .windows (family s)) ∧
    ∀ v err, Reply u v →
      if returned v = invalid then
        opened (returned v) err = Next.lookup none err ∧
        ∃ z, Single b v (rejectTrace b s) z ∧
          Recover b s post z none err ((launchTrace b s).length + 1 + (rejectTrace b s).length)
      else
        opened (returned v) err = .configure (returned v) ∧
        ∃ z, Single b v (admitTrace b s) z ∧
          Configure b s post z (returned v) ((launchTrace b s).length + 1 + (admitTrace b s).length)

def ReferenceClaim := Results (fun _ s t a _ => Output s t a)
def ABIClaim := Results (fun _ s t _ _ => Preserved s t)
def MemoryClaim := Results (fun _ s t _ _ => Footprint s t)
def TerminationClaim := Results (fun _ _ _ _ count => count ≤ 80)
def EffectsClaim := Results (fun _ s t a _ => Preserved s t ∧ Output s t a ∧ Footprint s t)

def PublicTraceClaim : Prop :=
  Results (fun b s _ _ _ =>
    ∀ y : State, y.sp = s.sp → context y = context s → family y = family s →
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
  ShellNonblock.ARM64.requirements.publicTrace ∧
  ShellNoConnreset.ARM64.requirements.publicTrace

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ | .str .X64 _ _
  | .addSubImm .W64 _ _ _ _ _ | .logicalShift _ .ORR _ _ _ .LSL 0
  | .addSubShift .W64 .SUB _ .xzr _ .LSL 0 | .moveWide .W64 .MOVZ _ _ _
  | .cbz .W64 _ _ _ | .ldr .W64 .X64 false _ _ | .ldr .W32 .W32 false _ _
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
  timing := instructions.all timingSafe = true ∧ PublicTraceClaim ∧ ShellNonblock.ARM64.requirements.timing ∧ ShellNoConnreset.ARM64.requirements.timing
  effects := EffectsClaim

end Libp2p.ShellUdpSocket.ARM64.Windows
