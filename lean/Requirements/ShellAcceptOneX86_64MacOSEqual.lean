import Requirements.ShellPrepareX86_64Equal
import Models.ShellAcceptOneX86_64MacOSTrace
namespace Libp2p.ShellAcceptOne.X86_64.MacOS
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def Output (s t : Cpu) (answer : Outcome) :=
  t.regs.rax = 0 ∧ t.mem.readSize .q (context s) = answer.result ∧
  match answer.owner with
  | .none => ∃ err, answer = failed err
  | .caller fd => fd ≠ invalid ∧ answer = ready fd

def Footprint (τ : Word) (s t : Cpu) :=
  ∀ x, ¬owned τ s x → t.mem.read x = s.mem.read x

abbrev Post := Word → Word → Cpu → Cpu → Outcome → Nat → Prop

def Single (r : Rights) (b : Word) (x : Cpu) (trace : List Observation) (u : Cpu) :=
  Segment r b x trace u ∧ ∀ w, Segment r b x trace w → w = u

def Conclude (r : Rights) (τ : Word) (b : Word) (s : Cpu) (post : Post) (x : Cpu) (answer : Outcome) (n : Nat) : Prop :=
  ∃ t, Single r b x (exitTrace b s) t ∧ post τ b s t answer (n + (exitTrace b s).length)

def Recover (r : Rights) (τ : Word) (b : Word) (s : Cpu) (post : Post) (v : Cpu) (handle : Option Word) (err : Code) (n : Nat) : Prop :=
  Native r (errorPC b) (errorRet b) v ∧
  ∀ y, ErrorReply τ v y err →
    match handle with
    | none => captured none err = Next.done (failed err) ∧
        ∃ z, Single r b y (abandonTrace τ b s) z ∧
          Conclude r τ b s post z (failed err) (n + 1 + (abandonTrace τ b s).length)
    | some fd => captured (some fd) err = .close fd err ∧
        ∃ z, Single r b y (releaseTrace τ b s) z ∧ CloseReady r b z fd ∧
          ∀ t, Reply τ z t → closed err = Next.done (failed err) ∧
            Conclude r τ b s post t (failed err) (n + 1 + (releaseTrace τ b s).length + 1)

def Configured (r : Rights) (τ : Word) (b : Word) (s : Cpu) (post : Post) (x : Cpu) (fd : Word) (last : Option Code) (n : Nat) : Prop :=
  match last with
  | none => configured fd none = Next.done (ready fd) ∧
      ∃ z, Single r b x (acceptTrace b s) z ∧
        Conclude r τ b s post z (ready fd) (n + (acceptTrace b s).length)
  | some err => configured fd (some err) = Next.lookup (some fd) err ∧
      ∃ z, Single r b x (denyTrace b s) z ∧
        Recover r τ b s post z (some fd) err (n + (denyTrace b s).length)

def Configure (r : Rights) (τ : Word) (b : Word) (s : Cpu) (post : Post) (x : Cpu) (fd : Word) (n : Nat) : Prop :=
  ShellPrepare.X86_64.Boundary r (SetupPC b) x ∧ ShellPrepare.X86_64.fd x = fd ∧
  ∀ prior, ShellPrepare.X86_64.Runs r (SetupPC b) x
    (fun b' x' t ans count => b' = SetupPC b → x' = x →
      ShellPrepare.X86_64.Preserved x t ∧ ShellPrepare.X86_64.Output x t ans ∧ ShellPrepare.X86_64.Footprint x t ∧
      Configured r τ b s post t fd ans.error (n + count))
    x prior none (darwin fd prior) .nonblock 0

def Results (post : Mem → Post) : Prop :=
  ∀ r τ b s, Boundary r τ b s →
    ∃ u, Single r b s (launchTrace b s) u ∧ SocketReady r b u (request (listener s) (peerPtr s) (lengthPtr s)) ∧
    ∀ v err, AcceptReply τ s u v →
      if returned v = invalid then
        opened (returned v) err = Next.lookup none err ∧
        ∃ z, Single r b v (rejectTrace b s) z ∧
          Recover r τ b s (post v.mem) z none err ((launchTrace b s).length + 1 + (rejectTrace b s).length)
      else
        opened (returned v) err = .configure (returned v) ∧
        (returned v ≠ listener s ∧ v.mem.readSize .q (lengthPtr s) ≤ 128) ∧
        ∃ z, Single r b v (admitTrace b s) z ∧
          Configure r τ b s (post v.mem) z (returned v) ((launchTrace b s).length + 1 + (admitTrace b s).length)

def ReferenceClaim := Results (fun snap _ _ s t a _ => Output s t a ∧ PeerEq s snap t.mem)
def ABIClaim := Results (fun _ _ _ s t _ _ => Preserved s t)
def MemoryClaim := Results (fun _ τ _ s t _ _ => Footprint τ s t)
def TerminationClaim := Results (fun _ _ _ _ _ _ count => count ≤ 100)
def EffectsClaim := Results (fun snap τ _ s t a _ => Preserved s t ∧ Output s t a ∧ Footprint τ s t ∧ PeerEq s snap t.mem)

def PublicTraceClaim : Prop :=
  Results (fun _ τ b s _ _ _ =>
    ∀ y : Cpu, y.regs.rsp = s.regs.rsp → context y = context s → listener y = listener s →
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
  ShellPrepare.X86_64.requirements.publicTrace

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
  timing := instructions.all timingSafe = true ∧ PublicTraceClaim ∧ ShellPrepare.X86_64.requirements.timing
  effects := EffectsClaim

end Libp2p.ShellAcceptOne.X86_64.MacOS
