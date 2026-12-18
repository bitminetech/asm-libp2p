import Models.ShellAcceptPendingARM64WindowsTrace
import Models.ShellAcceptPendingPlan
namespace Libp2p.ShellAcceptPending.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


def scanTrace (b : Word) (s : State) (q : Request) (j : Nat) : Nat → List Observation
  | 0 => fullTrace b s
  | n+1 => testTrace b s (slotPtr s j) ++
      if q.slots j = ShellAcceptOne.invalid then [] else advanceTrace b s ++ scanTrace b s q (j+1) n

def launchTrace (b : Word) (s : State) (q : Request) :=
  (saveTrace b s ++ indexTrace b s ++ roomTrace b s) ++
    if q.room < 56 then [] else initTrace b s ++ scanTrace b s q 0 16

def exitTrace (b : Word) (s : State) := okTrace b s ++ leaveTrace b s

end Libp2p.ShellAcceptPending.ARM64.Windows
