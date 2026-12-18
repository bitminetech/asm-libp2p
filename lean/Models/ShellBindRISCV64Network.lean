import Models.ShellBindRISCV64Cycle
namespace Libp2p.ShellBind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

abbrev Next := Word → Machine → Prop

structure OpenSocketCall (p : Placement) (base : Address) (state : Args) (u : Machine) : Prop where
  ready : Ready base state 31 u
  arg10 : u.regs.get? .x10 = some (family .linux state.request)
  arg11 : u.regs.get? .x11 = some (526338)
  arg12 : u.regs.get? .x12 = some (0)
  arg17 : u.regs.get? .x17 = some (198)

def DoOpenSocket (p : Placement) (base : Address) (state : Args) (stop : Word)
    (x : Machine) (tr : List Observation) (next : Next) :=
  ∃ u, Run p base state stop x (tr ++ openSocketTrace base) u ∧
    OpenSocketCall p base state u ∧ ∀ res t, Reply p base state 31 res u t → next res t

structure V6Call (p : Placement) (base : Address) (state : Args) (fd : Word) (u : Machine) : Prop where
  ready : Ready base state 44 u
  arg10 : u.regs.get? .x10 = some (fd)
  arg11 : u.regs.get? .x11 = some (41)
  arg12 : u.regs.get? .x12 = some (26)
  arg13 : u.regs.get? .x13 = some (state.frame+200)
  arg14 : u.regs.get? .x14 = some (4)
  arg17 : u.regs.get? .x17 = some (208)
  initial : readAt p u (state.frame+200) = 1

def DoV6 (p : Placement) (base : Address) (state : Args) (stop : Word) (fd : Word)
    (x : Machine) (tr : List Observation) (next : Next) :=
  ∃ u, Run p base state stop x (tr ++ v6Trace base state) u ∧
    V6Call p base state fd u ∧ ∀ res t, Reply p base state 44 res u t → next res t

structure RecvBufCall (p : Placement) (base : Address) (state : Args) (fd : Word) (u : Machine) : Prop where
  ready : Ready base state 53 u
  arg10 : u.regs.get? .x10 = some (fd)
  arg11 : u.regs.get? .x11 = some (1)
  arg12 : u.regs.get? .x12 = some (8)
  arg13 : u.regs.get? .x13 = some (state.frame+200)
  arg14 : u.regs.get? .x14 = some (4)
  arg17 : u.regs.get? .x17 = some (208)
  initial : readAt p u (state.frame+200) = 4194304

def DoRecvBuf (p : Placement) (base : Address) (state : Args) (stop : Word) (fd : Word)
    (x : Machine) (tr : List Observation) (next : Next) :=
  ∃ u, Run p base state stop x (tr ++ recvBufTrace base state) u ∧
    RecvBufCall p base state fd u ∧ ∀ res t, Reply p base state 53 res u t → next res t

structure SendBufCall (p : Placement) (base : Address) (state : Args) (fd : Word) (u : Machine) : Prop where
  ready : Ready base state 62 u
  arg10 : u.regs.get? .x10 = some (fd)
  arg11 : u.regs.get? .x11 = some (1)
  arg12 : u.regs.get? .x12 = some (7)
  arg13 : u.regs.get? .x13 = some (state.frame+200)
  arg14 : u.regs.get? .x14 = some (4)
  arg17 : u.regs.get? .x17 = some (208)
  initial : readAt p u (state.frame+200) = 4194304

def DoSendBuf (p : Placement) (base : Address) (state : Args) (stop : Word) (fd : Word)
    (x : Machine) (tr : List Observation) (next : Next) :=
  ∃ u, Run p base state stop x (tr ++ sendBufTrace base state) u ∧
    SendBufCall p base state fd u ∧ ∀ res t, Reply p base state 62 res u t → next res t

structure BindSocketCall (p : Placement) (base : Address) (state : Args) (fd : Word) (origin : Machine) (u : Machine) : Prop where
  ready : Ready base state 71 u
  arg10 : u.regs.get? .x10 = some (fd)
  arg11 : u.regs.get? .x11 = some (source state)
  arg12 : u.regs.get? .x12 = some (ShellSockaddr.resultLength state.request.address)
  arg17 : u.regs.get? .x17 = some (200)
  supplied : u.mem = origin.mem
  buffer : Permission p (source state) 132

def DoBindSocket (p : Placement) (base : Address) (state : Args) (stop : Word) (fd : Word) (origin : Machine)
    (x : Machine) (tr : List Observation) (next : Next) :=
  ∃ u, Run p base state stop x (tr ++ bindSocketTrace base state) u ∧
    BindSocketCall p base state fd origin u ∧ ∀ res t, Reply p base state 71 res u t → next res t

structure LocalNameCall (p : Placement) (base : Address) (state : Args) (fd : Word) (u : Machine) : Prop where
  ready : Ready base state 79 u
  arg10 : u.regs.get? .x10 = some (fd)
  arg11 : u.regs.get? .x11 = some (source state)
  arg12 : u.regs.get? .x12 = some (lengthPtr state)
  arg17 : u.regs.get? .x17 = some (204)
  initial : readAt p u (lengthPtr state) = 128
  buffer : Permission p (source state) 132

def DoLocalName (p : Placement) (base : Address) (state : Args) (stop : Word) (fd : Word)
    (x : Machine) (tr : List Observation) (next : Next) :=
  ∃ u, Run p base state stop x (tr ++ localNameTrace base state) u ∧
    LocalNameCall p base state fd u ∧ ∀ res t, Reply p base state 79 res u t → next res t

structure CloseSocketCall (p : Placement) (base : Address) (state : Args) (fd : Word) (err : Word) (u : Machine) : Prop where
  ready : Ready base state 99 u
  arg10 : u.regs.get? .x10 = some (fd)
  arg17 : u.regs.get? .x17 = some (57)
  saved : u.regs.get? .x21 = some err

def DoCloseSocket (p : Placement) (base : Address) (state : Args) (stop : Word) (fd : Word) (err : Word)
    (x : Machine) (tr : List Observation) (next : Next) :=
  ∃ u, Run p base state stop x (tr ++ closeSocketTrace base) u ∧
    CloseSocketCall p base state fd err u ∧ ∀ res t, Reply p base state 99 res u t → next res t

end Libp2p.ShellBind.RISCV64
