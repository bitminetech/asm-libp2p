import Models.ShellFlushARM64WindowsNative
namespace Libp2p.ShellFlush.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


abbrev Continue := State → List Observation → Prop

def answered (b : Word) (s : State) (rc : Reply) :=
  replyTrace b s ++ match rc with
    | .blocked => []
    | .accepted 0 => zeroTrace b s
    | .failed _ => zeroTrace b s ++ testTrace b s ++ failedTrace b s
    | .accepted (_+1) => zeroTrace b s ++ testTrace b s ++ creditTrace b s

def resumeRun (b : Word) (s : State) (rc : Reply) (post : Continue) (v : State) :=
  if rawResult rc = -1 then
    ∃ u, Single b v (checkTrace b s ++ errnoTrace b s) u ∧
      Native b (errnoBase b) (b+112) u ∧
      ∀ t, ErrorReply (errorCode rc) u t → post t (negativeTrace b s ++ answered b s rc)
  else post v (checkTrace b s ++ answered b s rc)

def Sends (b : Word) (s : State) (l : ShellDrop.Lease)
    (post : Continue) : List Attempt → State → List Observation → Prop
  | [], y, tr => post y tr
  | x::xs, y, tr =>
    ∃ u, Single b y (tr ++ sendTrace b s) u ∧ SendReady b s l x u ∧
      ∀ v, SendReply x.reply u v →
        resumeRun b s x.reply (Sends b s l post xs) v

end Libp2p.ShellFlush.ARM64.Windows
