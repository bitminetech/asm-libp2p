import Models.ShellFlushARM64MacOSLinked
namespace Libp2p.ShellFlush.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


def Body (s : State) := Contains (payload s) (used s)

def Shifted (τ : Word) (s : State) (n : Nat) (m : Memory) :=
  (∀ p, ¬temporary τ s p → ¬Body s p → m.cells p = s.mem.cells p) ∧
  ∀ j < used s, Copy.ARM64.byteView m ((payload s).toNat+j) =
    Copy.ARM64.byteView s.mem ((payload s).toNat + (if j < used s - n then n+j else j))

def Output (τ : Word) (s : State) (q : ShellConnEvent.Request) (res : Result) (t : State) :=
  t.readReg64 .x0 = res.status ∧
  ∃ m, (res.sent ≠ 0 → res.error = 0 → Shifted τ s res.sent m) ∧
    ∀ p, ¬temporary τ s p → t.mem.cells p =
      (finish Memory.write64 (fun _ _ => m) (context s) (events s) q (used s) res s.mem).cells p

def releaseRun (b : Word) (s : State) (q : ShellConnEvent.Request) (l : ShellDrop.Lease) (res : Result) (post : Final) (y : State) (tr : List Observation) :=
  let a := dropBase b
  let request := closedEvent q res.sent res.error
  ∃ t, Single b y (tr ++ dropTrace b s) t ∧
    ShellDrop.ARM64.MacOS.Boundary a t l request ∧
    ShellDrop.released l request = released l res ∧ ShellDrop.remaining l request = none ∧
    ∃ x, ShellDrop.ARM64.MacOS.Single a t (ShellDrop.ARM64.MacOS.checkTrace a t) x ∧
      ∃ u, ShellDrop.ARM64.MacOS.Single a x (ShellDrop.ARM64.MacOS.takeTrace a t request) u ∧
        ShellDrop.ARM64.MacOS.CloseReady a l u ∧
        ∀ v, ShellDrop.ARM64.MacOS.Reply u v →
          ∃ w, ShellDrop.ARM64.MacOS.Single a v (ShellDrop.ARM64.MacOS.doneTrace a t) w ∧
            finishRun b s post w []

def notifyRun (b : Word) (s : State) (q : ShellConnEvent.Request) (l : ShellDrop.Lease) (res : Result) (post : Final) (y : State) (tr : List Observation) :=
  let a := eventBase b
  let request := sentEvent q res.sent
  ∃ t, Single b y (tr ++ notifyTrace b s) t ∧
    ShellConnEvent.ARM64.CallBoundary a t request ∧
    ∃ v, ShellConnEvent.ARM64.Run a t v request ∧
      if res.error = 0 then finishRun b s post v (normalTrace b s)
      else releaseRun b s q l res post v (normalTrace b s ++ skipTrace b s)

def report (b : Word) (s : State) (q : ShellConnEvent.Request) (l : ShellDrop.Lease) (res : Result) (post : Final) (y : State) (tr : List Observation) :=
  if res.error ≠ 0 then
    if res.sent = 0 then releaseRun b s q l res post y tr
    else notifyRun b s q l res post y tr
  else if res.sent = 0 then finishRun b s post y (tr ++ compactTrace b s)
  else
    ∃ t, Single b y (tr ++ (compactTrace b s ++ moveTrace b s)) t ∧
      Copy.ARM64.Entry (moveBase b) t 0 (used s) ∧
      (Copy.ARM64.readJob t).toJob = ShellMove.job (used s) res.sent ∧
      ∃ v, Copy.ARM64.Serial (moveBase b) t v ∧ notifyRun b s q l res post v (countTrace b s)

end Libp2p.ShellFlush.ARM64.MacOS
