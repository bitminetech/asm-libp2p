import Models.ShellFlushARM64LinuxNative
namespace Libp2p.ShellFlush.ARM64.Linux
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
  post v (answered b s rc)

def Sends (b : Word) (s : State) (l : ShellDrop.Lease)
    (post : Continue) : List Attempt → State → List Observation → Prop
  | [], y, tr => post y tr
  | x::xs, y, tr =>
    ∃ u, Single b y (tr ++ sendTrace b s) u ∧ SendReady b s l x u ∧
      ∀ v, SendReply x.reply u v →
        resumeRun b s x.reply (Sends b s l post xs) v

end Libp2p.ShellFlush.ARM64.Linux
