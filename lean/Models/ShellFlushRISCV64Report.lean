import Models.ShellFlushRISCV64Linked
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open ShellConnEvent

def Shifted (p : Placement) (s : Machine) (q : Args) (n : Nat) (u : Machine) :=
  (∀ x, ¬InRange p q.frame 160 x → ¬InRange p (payload q) q.used x →
    u.mem[x.toNat]? = s.mem[x.toNat]?) ∧
  ∀ j < q.used,
    (p.view u).byteAt (payload q + word j) =
      (p.view s).byteAt (payload q + word (if j < q.used - n then n+j else j))

def Output (p : Placement) (s : Machine) (q : Args) (r : Result) (t : Machine) :=
  t.regs.get? .x10 = some r.status ∧
  ∃ u, (r.sent ≠ 0 → r.error = 0 → Shifted p s q r.sent u) ∧
    ∀ x, ¬InRange p q.frame 160 x → t.mem[x.toNat]? =
      (finish (ShellDrop.RISCV64.store p) (fun _ _ => u)
        q.ctx q.events q.request q.used r s).mem[x.toNat]?

def Frame (p : Placement) (s : Machine) (q : Args) (t : Machine) :=
  ∀ x, ¬owned p q x → t.mem[x.toNat]? = s.mem[x.toNat]?

abbrev Final := Machine → Prop

def finishRun (p : Placement) (b : Word) (q : Args) (stop : Word) (post : Final)
    (s : Machine) (tr : List Observation) :=
  ∃ t, Run p b q stop s (tr ++ okTrace b ++ leaveTrace b q) t ∧ post t

def releaseRun (p : Placement) (b : Word) (q : Args) (stop : Word) (r : Result)
    (post : Final) (s : Machine) (tr : List Observation) :=
  let a := dropBase b
  let request := closedEvent q.request r.sent r.error
  let safe := ShellDrop.RISCV64.PeerSafe p a q.events q.ctx (descriptor q) (b+280) request
  ∃ t, Run p b q stop s (tr ++ dropTrace b q) t ∧
    ShellDrop.RISCV64.Boundary p t a q.events q.ctx (descriptor q) (b+280) request q.lease ∧
    ShellDrop.released q.lease request = released q.lease r ∧
    ShellDrop.remaining q.lease request = none ∧
    ∃ u, ShellDrop.RISCV64.Segment a (b+280) safe t
        (ShellDrop.RISCV64.before a q.events q.ctx (descriptor q) request) u ∧
      ShellDrop.RISCV64.CloseReady a q.lease u ∧
      ∀ v, ShellDrop.RISCV64.Reply p a u v →
        ∃ w, ShellDrop.RISCV64.Segment a (b+280) safe v (ShellDrop.RISCV64.after a) w ∧
          finishRun p b q stop post w []

def notifyRun (p : Placement) (b : Word) (q : Args) (stop : Word) (r : Result)
    (post : Final) (s : Machine) (tr : List Observation) :=
  let a := eventBase b
  let request := sentEvent q.request r.sent
  ∃ t, Run p b q stop s (tr ++ notifyTrace b q) t ∧
    ShellConnEvent.RISCV64.Boundary p t a q.events (descriptor q) (b+240) request ∧
    ∃ v, ShellConnEvent.RISCV64.ClosedExecution a (b+240)
      (ShellConnEvent.RISCV64.PeerSafe p a q.events (descriptor q) (b+240) request)
      t (ShellConnEvent.RISCV64.publicTrace a q.events (descriptor q) request) v ∧
      if r.error = 0 then finishRun p b q stop post v (normalTrace b)
      else releaseRun p b q stop r post v [event b 60,event b 61]

def report (p : Placement) (b : Word) (q : Args) (stop : Word) (r : Result)
    (post : Final) (s : Machine) (tr : List Observation) :=
  if r.error ≠ 0 then
    if r.sent = 0 then releaseRun p b q stop r post s tr
    else notifyRun p b q stop r post s tr
  else if r.sent = 0 then finishRun p b q stop post s (tr ++ [event b 37])
  else
    ∃ t, Run p b q stop s (tr ++ compactTrace b q) t ∧
      Copy.RISCV64.Entry p (moveBase b) (descriptor q) (descriptor q) (payload q) (b+200) (inputs q) t ∧
      (Copy.RISCV64.readCopyJob p t (descriptor q)).toJob = ShellMove.job q.used r.sent ∧
      ∃ v, Copy.RISCV64.Serial (moveBase b) (descriptor q) (descriptor q) (payload q)
        (b+200) p t v ∧ notifyRun p b q stop r post v [event b 50 (some (q.ctx+24,8))]

end Libp2p.ShellFlush.RISCV64
