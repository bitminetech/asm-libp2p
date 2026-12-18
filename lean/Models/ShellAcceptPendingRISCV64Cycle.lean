import Models.ShellAcceptPendingRISCV64Native
namespace Libp2p.ShellAcceptPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (patchWord applyPeerWrites)
open ShellAddress.RISCV64 (value publicTrace referenceState)

def Converted (p : Placement) (base : Address) (state : Args) (q : Request)
    (src : ShellAddress.NativeValue) (u v : Machine) :=
  let target := addressBase base
  let input := source state
  let output := dest state q+24
  let sizePtr := lengthPtr state
  let back := base+220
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

def stackImage (p : Placement) (state : Args) (stop : Address) (t : Machine) :=
  let m0 := patchWord t (p.physical (state.frame+word 0)) (stop)
  let m1 := patchWord m0 (p.physical (state.frame+word 8)) (state.saved .x9)
  let m2 := patchWord m1 (p.physical (state.frame+word 16)) (state.saved .x18)
  let m3 := patchWord m2 (p.physical (state.frame+word 24)) (state.saved .x19)
  let m4 := patchWord m3 (p.physical (state.frame+word 32)) (state.saved .x20)
  let m5 := patchWord m4 (p.physical (state.frame+word 40)) (state.saved .x21)
  let m6 := patchWord m5 (p.physical (state.frame+word 48)) (state.saved .x22)
  m6


def cleared (p : Placement) (state : Args) (u : Machine) :=
  let ptr := dest state state.request
  let a := patchWord u (p.physical (ptr+24)) 0
  let b := patchWord a (p.physical (ptr+32)) 0
  let c := patchWord b (p.physical (ptr+40)) 0
  patchWord c (p.physical (ptr+48)) 0

def published (p : Placement) (state : Args) (d : Reply) (u : Machine) :=
  match reference .linux state.request d with
  | none => u
  | some out =>
    let ptr := dest state state.request
    let a := patchWord u (p.physical (state.slot out.slot)) out.token
    let b := patchWord a (p.physical ptr) 56
    let c := patchWord b (p.physical (ptr+8)) 1
    let f := patchWord c (p.physical (ptr+16)) out.token
    patchWord f (p.physical (state.events+16)) (word (newCount state.request (some out)))

def Finished (p : Placement) (s : Machine) (base : Address) (state : Args) (stop : Address)
    (y : Machine) (tr : List Observation) (old : Machine) :=
  ∃ u, Run p base state stop y (tr ++ okTrace base ++ leaveTrace base state) u ∧
    Preserved p s state stop u ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = old.mem ∧
    ∀ x, ¬changes p state x → u.mem[x.toNat]? = s.mem[x.toNat]?

def Report (p : Placement) (s : Machine) (base : Address) (state : Args) (stop : Address)
    (j : Nat) (d : Reply) (v : Machine) :=
  ∃ a w, Run p base state stop v
      (clearTrace base state state.request ++ addressTrace base) a ∧
    a.mem = (cleared p state v).mem ∧ Converted p base state state.request d.peer a w ∧
    Finished p s base state stop w (recordTrace base state state.request j) (published p state d w)

def Decision (p : Placement) (s : Machine) (base : Address) (state : Args) (stop : Address)
    (j : Nat) (d : Reply) (t : Machine) :=
  if failed d then Finished p s base state stop t (resultTrace base) (published p state d t)
  else ∃ u, Run p base state stop t (resultTrace base ++ optionTrace base state) u ∧
    OptionReady p base state d.result u ∧ u.mem = (patchWord t (p.physical (state.frame+200)) 1).mem ∧
    ∀ v, OptionReply p base u v → Report p s base state stop j d v

def Executed (p : Placement) (s : Machine) (base : Address) (state : Args) (stop : Address) :=
  let frame := stackImage p state stop s
  match reserve state.request with
  | none => Finished p s base state stop s (launchTrace base state) frame
  | some j =>
    ∃ u, Run p base state stop s (launchTrace base state ++ acceptTrace base state) u ∧
      Ready p base state u ∧ u.mem = (patchWord frame (p.physical (lengthPtr state)) 128).mem ∧
      ∀ d v, Resume p base state d u v → Decision p s base state stop j d v

end Libp2p.ShellAcceptPending.RISCV64
