import Models.ShellListenRISCV64Native
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (patchWord applyPeerWrites)
open ShellAddress.RISCV64 (value publicTrace referenceState)

def Converted (p : Placement) (base : Address) (state : Args)
    (src : ShellAddress.NativeValue) (u v : Machine) :=
  let target := addressBase base
  let input := source state
  let output := state.result+8
  let sizePtr := lengthPtr state
  let back := base+256
  let safe := ShellAddress.RISCV64.PeerSafe p u target input output sizePtr back
  let tr := publicTrace target input output sizePtr (ShellAddress.classify .linux src)
  ShellAddress.RISCV64.Entry p u target input output sizePtr back ∧
    value p u input sizePtr = src ∧
    ShellAddress.RISCV64.ClosedExecution target back safe u tr v ∧
    (∀ slots : List (List (Address × BitVec 8)), slots.length = tr.length+1 →
      (∀ w ∈ slots.flatten, safe w.1) →
        ShellAddress.RISCV64.Interleaves target back safe u tr (applyPeerWrites v slots.flatten)) ∧
    v.regs.get? .x10 = some (ShellAddress.status (ShellAddress.reference .linux src)) ∧
    v.mem = (referenceState p u input output sizePtr).mem

def Encoded (p : Placement) (base : Address) (state : Args) (u v : Machine) :=
  let target := sockaddrBase base
  let input := state.input
  let output := source state
  let sizePtr := lengthPtr state
  let back := base+164
  let safe := ShellSockaddr.RISCV64.PeerSafe p target input output sizePtr back
  let tr := ShellSockaddr.RISCV64.publicTrace target input output sizePtr (state.request.address.family == 6)
  ShellSockaddr.RISCV64.Entry p u target input output sizePtr back ∧
    ShellSockaddr.RISCV64.addressValue p u input = state.request.address ∧
    ShellSockaddr.RISCV64.ClosedExecution target back safe u tr v ∧
    (∀ slots : List (List (Address × BitVec 8)), slots.length = tr.length+1 →
      (∀ w ∈ slots.flatten, safe w.1) →
        ShellSockaddr.RISCV64.Interleaves target back safe u tr (applyPeerWrites v slots.flatten)) ∧
    v.regs.get? .x10 = some 0#64 ∧
    v.mem = (ShellSockaddr.RISCV64.referenceState p u input output sizePtr).mem

end Libp2p.ShellListen.RISCV64
