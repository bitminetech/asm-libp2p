import Requirements.PeerFindARM64Bounds

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event)
open VarintLength.ARM64 (applyStateWrites)
open Copy.ARM64 (Peer)

inductive ObservedStep (base : Address) : Event → State → State → Prop where
  | wrapper {s : State} (i : Fin words.length) (pc : s.pc = site base i)
      (live : s.status = .Running)
      (loaded : (program base).fetchMem s.mem s.pc = some instructions[i.val]!)
      (grant : granted s instructions[i.val]!) :
      ObservedStep base (s.pc, accessAt s instructions[i.val]!) s
        ((program base).evalInst instructions[i.val]! s)
  | comparison {e : Event} {s t : State} :
      ByteComparison.ARM64.ObservedStep (compareAt base) e s t → ObservedStep base e s t

inductive Path (base : Address) : List Event → State → State → Prop where
  | done (s : State) : Path base [] s s
  | next {e es s t u} : ObservedStep base e s t → Path base es t u → Path base (e :: es) s u

inductive Scheduled (base : Address) : List (List Peer) → List Event → State → State → Prop where
  | done (s : State) (last : List Peer) : Scheduled base [last] [] s (applyStateWrites s last)
  | next (first : List Peer) {s t u e es later} :
      ObservedStep base e (applyStateWrites s first) t → Scheduled base later es t u →
      Scheduled base (first :: later) (e :: es) s u

def prefixBytes (id : PeerID) :=
  EthLib.Base.readBytes id.bytes 0 id.length (by simpa [id.sizeFits] using id.lengthFits)

structure SameID (x y : PeerID) : Prop where
  length : x.length = y.length
  bytes : (prefixBytes x).toArray = (prefixBytes y).toArray

def SameRecords : List Entry → List Entry → Prop
  | [], [] => True
  | x :: xs, y :: ys =>
    (x.occupancy = 0#32 ↔ y.occupancy = 0#32) ∧
    (x.occupancy ≠ 0#32 → SameID x.id y.id) ∧ SameRecords xs ys
  | _, _ => False

structure SamePlacement (s t : State) : Prop where
  stack : s.sp = t.sp
  statePtr : s.readReg64 .x0 = t.readReg64 .x0
  queryPtr : s.readReg64 .x1 = t.readReg64 .x1
  lengthPtr : s.readReg64 inputLength = t.readReg64 inputLength
  outputPtr : s.readReg64 output = t.readReg64 output

end Libp2p.PeerFind.ARM64
