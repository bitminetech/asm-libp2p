import Models.ShellListenRISCV64Network
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (patchWord)

def published (p : Placement) (state : Args) (d : Response) (u : Machine) :=
  let out := reference .linux state.request d
  match out.resource with
  | .install j fd =>
    let w := patchWord u (p.physical (state.slot j)) fd
    patchWord w (p.physical (state.ctx+32)) (word (newCount state.request out))
  | _ => patchWord u (p.physical state.result) out.error

def Finished (p : Placement) (s : Machine) (base : Address) (state : Args) (stop : Address)
    (y : Machine) (tr : List Observation) (old : Machine) :=
  ∃ u, Run p base state stop y (tr ++ okTrace base ++ leaveTrace base state) u ∧
    Preserved p s state stop u ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = old.mem ∧
    ∀ x, ¬changes p state x → u.mem[x.toNat]? = s.mem[x.toNat]?

def Fail (p : Placement) (s : Machine) (base : Address) (state : Args) (stop : Word)
    (x : Machine) (tr : List Observation) (d : Response) :=
  ∃ old, Cleared p s state old ∧ Finished p s base state stop x (tr ++ failureTrace base state)
    (published p state d old)

def Cleanup (p : Placement) (s : Machine) (base : Address) (state : Args) (stop fd res : Word)
    (cause : Word → Response) (x : Machine) (tr : List Observation) :=
  DoCloseSocket p base state stop fd (-res) x tr fun _ v =>
    Cleared p s state v ∧ Finished p s base state stop v (failureTrace base state)
      (published p state (cause (-res)) v)

def Record (p : Placement) (s : Machine) (base : Address) (state : Args) (stop fd : Word)
    (x : Machine) (tr : List Observation) :=
  let addr := ShellAddress.RISCV64.value p x (source state) (lengthPtr state)
  ∃ a w, Run p base state stop x (tr ++ addressTrace base) a ∧ a.mem = x.mem ∧
    Cleared p s state a ∧ Converted p base state addr a w ∧
    Finished p s base state stop w (installTrace base state) (published p state (.bound fd addr) w)

def ReadName (p : Placement) (s : Machine) (base : Address) (state : Args) (stop fd : Word)
    (x : Machine) (tr : List Observation) :=
  DoLocalName p base state stop fd x tr fun res v =>
    if res.toInt < 0 then Cleanup p s base state stop fd res (.nameError fd) v (localNameTestTrace base)
    else Record p s base state stop fd v (localNameTestTrace base)

def Listen (p : Placement) (s : Machine) (base : Address) (state : Args) (stop fd : Word)
    (x : Machine) (tr : List Observation) :=
  DoListenSocket p base state stop fd x tr fun res v =>
    if res.toInt < 0 then Cleanup p s base state stop fd res (.listenError fd) v (listenSocketTestTrace base)
    else ReadName p s base state stop fd v (listenSocketTestTrace base)

def Bind (p : Placement) (s : Machine) (base : Address) (state : Args) (stop fd : Word)
    (x : Machine) (tr : List Observation) :=
  ∃ a w, Run p base state stop x (tr ++ sockaddrTrace base) a ∧ Cleared p s state a ∧
    Encoded p base state a w ∧
    DoBindSocket p base state stop fd w w [] fun res v =>
      if res.toInt < 0 then Cleanup p s base state stop fd res (.bindError fd) v (bindSocketTestTrace base)
      else Listen p s base state stop fd v (bindSocketTestTrace base)

def Configure (p : Placement) (s : Machine) (base : Address) (state : Args) (stop fd : Word) (x : Machine) :=
  DoListenOpt p base state stop fd x (openedTrace base ++ keepSocketTrace base) fun _ y =>
    if state.request.address.family = 6 then DoV6 p base state stop fd y (v6TestTrace base) fun _ z =>
      Bind p s base state stop fd z []
    else Bind p s base state stop fd y (v6TestTrace base)

def Decision (p : Placement) (s : Machine) (base : Address) (state : Args) (stop : Word) (fd : Word) (x : Machine) :=
  if fd.toInt < 0 then
    Fail p s base state stop x (openedTrace base ++ openFailedTrace base) (.openError (-fd))
  else Configure p s base state stop fd x

def Executed (p : Placement) (s : Machine) (base : Address) (state : Args) (stop : Word) :=
  let tr := enterTrace base state ++ clearTrace base state ++ capacityTrace base state
  if 4 ≤ state.request.count then Fail p s base state stop s tr (.openError (invalid .linux))
  else DoOpenSocket p base state stop s (tr ++ familyTestTrace base state ++
    (if state.request.address.family = 6 then ipv6Trace base else []))
    (Decision p s base state stop)

end Libp2p.ShellListen.RISCV64
