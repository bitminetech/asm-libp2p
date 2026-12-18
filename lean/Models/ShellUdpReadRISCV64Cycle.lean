import Models.ShellUdpReadRISCV64Native
namespace Libp2p.ShellUdpRead.RISCV64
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
  let back := base+176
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

def publish (p : Placement) (state : Args) (q : Request) (n : Nat) (u : Machine) :=
  let ptr := dest state q
  let a := patchWord u (p.physical ptr) (word (size n))
  let b := patchWord a (p.physical (ptr+8)) 24
  let c := patchWord b (p.physical (ptr+16)) (word q.index)
  let d := patchWord c (p.physical (ptr+56)) (word n)
  patchWord d (p.physical (state.events+16)) (word (q.count+size n))

abbrev Continue := Machine → List Observation → Machine → Prop

def finishRun (p : Placement) (s : Machine) (base : Address) (state : Args) (stop : Address)
    (y : Machine) (tr : List Observation) (old : Machine) :=
  ∃ u, Run p base state stop y (tr ++ okTrace base ++ leaveTrace base state) u ∧
    Preserved p s state stop u ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = old.mem ∧
    ∀ x, ¬changes p state x → u.mem[x.toNat]? = s.mem[x.toNat]?

def receiveOne (p : Placement) (base : Address) (state : Args) (stop : Address)
    (q : Request) (d : Reply) (y : Machine) (tr : List Observation) (old : Machine) (next : Continue) :=
  ∃ u, Run p base state stop y (tr ++ (roomTrace base state ++ receiveTrace base state)) u ∧
    Ready p base state q u ∧
    (∀ x, ¬InRange p state.frame 208 x → u.mem[x.toNat]? = old.mem[x.toNat]?) ∧
    ∀ v, Resume p base state q d u v → Copied p state q d v ∧
      match d.sender with
      | none => next v (resultTrace base) v
      | some src =>
        ∃ a w, Run p base state stop v (resultTrace base ++ addressTrace base) a ∧
          a.mem = v.mem ∧ Converted p base state q src a w ∧ next w (testTrace base) w

def loop (p : Placement) (s : Machine) (base : Address) (state : Args) (stop : Address) :
    Drain → Request → Continue
  | .full, _, y, tr, old => finishRun p s base state stop y (tr ++ roomTrace base state) old
  | .stopped d, q, y, tr, old =>
    receiveOne p base state stop q d y tr old (finishRun p s base state stop)
  | .received d _ tail, q, y, tr, old =>
    receiveOne p base state stop q d y tr old (fun a seen w =>
      loop p s base state stop tail (advance q d.bytes.length) a
        (seen ++ recordTrace base state q) (publish p state q d.bytes.length w))

def putWord (p : Placement) (s : Machine) (address value : Address) :=
  patchWord s (p.physical address) value

def initialFrame (p : Placement) (state : Args) (stop : Address) (t : Machine) :=
  let m0 := putWord p t (state.frame+word 0) (stop)
  let m1 := putWord p m0 (state.frame+word 8) (state.saved .x9)
  let m2 := putWord p m1 (state.frame+word 16) (state.saved .x18)
  let m3 := putWord p m2 (state.frame+word 24) (state.saved .x19)
  let m4 := putWord p m3 (state.frame+word 32) (state.saved .x20)
  let m5 := putWord p m4 (state.frame+word 40) (state.saved .x21)
  let m6 := putWord p m5 (state.frame+word 48) (state.saved .x22)
  m6

def Executed (p : Placement) (s : Machine) (base : Address) (state : Args)
    (stop : Address) (read : Service) :=
  loop p s base state stop (reference .linux state.request read) state.request
    s (enterTrace base state) (initialFrame p state stop s)

end Libp2p.ShellUdpRead.RISCV64
