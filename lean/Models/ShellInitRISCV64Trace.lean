import Models.ShellInitRISCV64Schedule
namespace Libp2p.ShellInit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open ShellLayout (Params)

def fillTrace (base : Address) (state : Args) (q : Params) :=
  beginFillTrace base state ++ (events (slotTrace base) 8 28 (state.ctx+40) ++
    (fixedTrace base state ++
    (events (recordTrace base) (ShellLayout.stride q) q.capacity.toNat (state.ctx+ShellLayout.entriesOffset q) ++
    readyTrace base state)))

def route (base : Address) (state : Args) (q : Params) :=
  match action q state.size with
  | .invalid => rejectTrace base
  | .short => shortTrace base state
  | .initialize => fillTrace base state q

def layoutTrace (base : Address) (state : Args) (q : Params) :=
  ShellLayout.RISCV64.publicTrace (layoutBase base) state.input state.frame q

def cost (base : Address) (state : Args) (q : Params) :=
  (enterTrace base state).length + (layoutTrace base state q).length +
  (route base state q).length + (leaveTrace base state).length

end Libp2p.ShellInit.RISCV64
