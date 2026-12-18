import Models.ShellFlushX86_64MacOSLinked
namespace Libp2p.ShellFlush.X86_64.MacOS
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


def Body (s : Cpu) := Region (payload s) (used s)

def Shifted (τ : Word) (s : Cpu) (n : Nat) (m : Mem) :=
  (∀ p, ¬temporary τ s p → ¬Body s p → m.read p = s.mem.read p) ∧
  ∀ j < used s, Copy.X86_64.byteView m ((payload s).toNat+j) =
    Copy.X86_64.byteView s.mem ((payload s).toNat + (if j < used s - n then n+j else j))

def Output (τ : Word) (s : Cpu) (q : ShellConnEvent.Request) (res : Result) (t : Cpu) :=
  t.regs.rax = res.status ∧
  ∃ m, (res.sent ≠ 0 → res.error = 0 → Shifted τ s res.sent m) ∧
    ∀ p, ¬temporary τ s p → t.mem.read p =
      (finish (fun m => Mem.writeSize m .q) (fun _ _ => m) (context s) (events s) q (used s) res s.mem).read p

def releaseRun (r : Rights) (b : Word) (s : Cpu) (q : ShellConnEvent.Request) (l : ShellDrop.Lease) (res : Result) (post : Final) (y : Cpu) (tr : List Observation) :=
  let a := dropBase b
  let request := closedEvent q res.sent res.error
  ∃ t, Single r b y (tr ++ dropTrace b s) t ∧
    ShellDrop.X86_64.MacOS.Boundary r a t l request ∧
    ShellDrop.released l request = released l res ∧ ShellDrop.remaining l request = none ∧
    ∃ x, ShellDrop.X86_64.MacOS.Single r a t (ShellDrop.X86_64.MacOS.checkTrace a t) x ∧
      ∃ u, ShellDrop.X86_64.MacOS.Single r a x (ShellDrop.X86_64.MacOS.takeTrace a t request) u ∧
        ShellDrop.X86_64.MacOS.CloseReady r a l u ∧
        ∀ v, ShellDrop.X86_64.MacOS.Reply u v →
          ∃ w, ShellDrop.X86_64.MacOS.Single r a v (ShellDrop.X86_64.MacOS.doneTrace a t) w ∧
            finishRun r b s post w []

def notifyRun (r : Rights) (b : Word) (s : Cpu) (q : ShellConnEvent.Request) (l : ShellDrop.Lease) (res : Result) (post : Final) (y : Cpu) (tr : List Observation) :=
  let a := eventBase b
  let request := sentEvent q res.sent
  ∃ t, Single r b y (tr ++ notifyTrace b s) t ∧
    ShellConnEvent.X86_64.Boundary (eventRights r) a t request ∧
    ∃ v, ShellConnEvent.X86_64.Run (eventRights r) a t v request ∧
      if res.error = 0 then finishRun r b s post v (normalTrace b s)
      else releaseRun r b s q l res post v (normalTrace b s ++ skipTrace b s)

def report (r : Rights) (b : Word) (s : Cpu) (q : ShellConnEvent.Request) (l : ShellDrop.Lease) (res : Result) (post : Final) (y : Cpu) (tr : List Observation) :=
  if res.error ≠ 0 then
    if res.sent = 0 then releaseRun r b s q l res post y tr
    else notifyRun r b s q l res post y tr
  else if res.sent = 0 then finishRun r b s post y (tr ++ compactTrace b s)
  else
    ∃ t, Single r b y (tr ++ (compactTrace b s ++ moveTrace b s)) t ∧
      Copy.X86_64.Entry (moveBase b) t 0 (used s) ∧
      (Copy.X86_64.readJob t).toJob = ShellMove.job (used s) res.sent ∧
      ∃ v, Copy.X86_64.Serial (moveBase b) t v ∧ notifyRun r b s q l res post v (countTrace b s)

end Libp2p.ShellFlush.X86_64.MacOS
