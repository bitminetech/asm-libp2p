import Requirements.ShellPrepareARM64Equal
import Models.ShellAcceptOneARM64MacOSTrace
namespace Libp2p.ShellAcceptOne.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def Output (s t : State) (answer : Outcome) :=
  t.readReg64 .x0 = 0 ∧ t.mem.read64 (context s) = answer.result ∧
  match answer.owner with
  | .none => ∃ err, answer = failed err
  | .caller fd => fd ≠ invalid ∧ answer = ready fd

def Footprint (τ : Word) (s t : State) :=
  ∀ x, ¬owned τ s x → t.mem.cells x = s.mem.cells x

abbrev Post := Word → Word → State → State → Outcome → Nat → Prop

def Single (b : Word) (x : State) (trace : List Observation) (u : State) :=
  Segment b x trace u ∧ ∀ w, Segment b x trace w → w = u

def Conclude (τ : Word) (b : Word) (s : State) (post : Post) (x : State) (answer : Outcome) (n : Nat) : Prop :=
  ∃ t, Single b x (exitTrace b s) t ∧ post τ b s t answer (n + (exitTrace b s).length)

def Recover (τ : Word) (b : Word) (s : State) (post : Post) (v : State) (handle : Option Word) (err : Code) (n : Nat) : Prop :=
  Native (errorPC b) (errorRet b) v ∧
  ∀ y, ErrorReply τ v y err →
    match handle with
    | none => captured none err = Next.done (failed err) ∧
        ∃ z, Single b y (abandonTrace τ b s) z ∧
          Conclude τ b s post z (failed err) (n + 1 + (abandonTrace τ b s).length)
    | some fd => captured (some fd) err = .close fd err ∧
        ∃ z, Single b y (releaseTrace τ b s) z ∧ CloseReady b z fd ∧
          ∀ t, Reply τ z t → closed err = Next.done (failed err) ∧
            Conclude τ b s post t (failed err) (n + 1 + (releaseTrace τ b s).length + 1)

def Configured (τ : Word) (b : Word) (s : State) (post : Post) (x : State) (fd : Word) (last : Option Code) (n : Nat) : Prop :=
  match last with
  | none => configured fd none = Next.done (ready fd) ∧
      ∃ z, Single b x (acceptTrace b s) z ∧
        Conclude τ b s post z (ready fd) (n + (acceptTrace b s).length)
  | some err => configured fd (some err) = Next.lookup (some fd) err ∧
      ∃ z, Single b x (denyTrace b s) z ∧
        Recover τ b s post z (some fd) err (n + (denyTrace b s).length)

def Configure (τ : Word) (b : Word) (s : State) (post : Post) (x : State) (fd : Word) (n : Nat) : Prop :=
  ShellPrepare.ARM64.Boundary (SetupPC b) x ∧ ShellPrepare.ARM64.fd x = fd ∧
  ∀ prior, ShellPrepare.ARM64.Runs (SetupPC b) x
    (fun b' x' t ans count => b' = SetupPC b → x' = x →
      ShellPrepare.ARM64.Preserved x t ∧ ShellPrepare.ARM64.Output x t ans ∧ ShellPrepare.ARM64.Footprint x t ∧
      Configured τ b s post t fd ans.error (n + count))
    x prior none (darwin fd prior) .nonblock 0

def Results (post : Memory → Post) : Prop :=
  ∀ τ b s, Boundary τ b s →
    ∃ u, Single b s (launchTrace b s) u ∧ SocketReady b u (request (listener s) (peerPtr s) (lengthPtr s)) ∧
    ∀ v err, AcceptReply τ s u v →
      if returned v = invalid then
        opened (returned v) err = Next.lookup none err ∧
        ∃ z, Single b v (rejectTrace b s) z ∧
          Recover τ b s (post v.mem) z none err ((launchTrace b s).length + 1 + (rejectTrace b s).length)
      else
        opened (returned v) err = .configure (returned v) ∧
        (returned v ≠ listener s ∧ v.mem.read64 (lengthPtr s) ≤ 128) ∧
        ∃ z, Single b v (admitTrace b s) z ∧
          Configure τ b s (post v.mem) z (returned v) ((launchTrace b s).length + 1 + (admitTrace b s).length)

def ReferenceClaim := Results (fun snap _ _ s t a _ => Output s t a ∧ PeerEq s snap t.mem)
def ABIClaim := Results (fun _ _ _ s t _ _ => Preserved s t)
def MemoryClaim := Results (fun _ τ _ s t _ _ => Footprint τ s t)
def TerminationClaim := Results (fun _ _ _ _ _ _ count => count ≤ 100)
def EffectsClaim := Results (fun snap τ _ s t a _ => Preserved s t ∧ Output s t a ∧ Footprint τ s t ∧ PeerEq s snap t.mem)

def PublicTraceClaim : Prop :=
  Results (fun _ τ b s _ _ _ =>
    ∀ y : State, y.sp = s.sp → context y = context s → listener y = listener s →
      peerPtr y = peerPtr s → lengthPtr y = lengthPtr s →
      (request (listener s) (peerPtr s) (lengthPtr s)) = (request (listener y) (peerPtr y) (lengthPtr y)) ∧
      (launchTrace b s) = (launchTrace b y) ∧
      (rejectTrace b s) = (rejectTrace b y) ∧
      (admitTrace b s) = (admitTrace b y) ∧
      (denyTrace b s) = (denyTrace b y) ∧
      (acceptTrace b s) = (acceptTrace b y) ∧
      (abandonTrace τ b s) = (abandonTrace τ b y) ∧
      (releaseTrace τ b s) = (releaseTrace τ b y) ∧
      (exitTrace b s) = (exitTrace b y)) ∧
  ShellPrepare.ARM64.requirements.publicTrace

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
  timing := instructions.all timingSafe = true ∧ PublicTraceClaim ∧ ShellPrepare.ARM64.requirements.timing
  effects := EffectsClaim

end Libp2p.ShellAcceptOne.ARM64.MacOS
