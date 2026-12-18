import Models.ShellFlushARM64MacOSDispatch
namespace Libp2p.ShellFlush.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


abbrev Final := State → Prop

def finishRun (b : Word) (s : State) (out : Final) (y : State) (tr : List Observation) :=
  ∃ t, Single b y (tr ++ okTrace b s ++ leaveTrace b s) t ∧ out t

def launch (τ : Word) (b : Word) (s : State) (q : ShellConnEvent.Request) (l : ShellDrop.Lease)
    (send : Service) (out : Final) (post : Continue) :=
  let enter := saveTrace b s ++ emptyTrace b s
  let reserve := enter ++ roomTrace b s
  if used s = 0 then finishRun b s out s enter
  else if q.room < 64 then ∃ t, Single b s (reserve ++ leaveTrace b s) t ∧ out t
  else Sends τ b s l post (plan q (used s) send) s (reserve ++ readyTrace b s)

end Libp2p.ShellFlush.ARM64.MacOS
