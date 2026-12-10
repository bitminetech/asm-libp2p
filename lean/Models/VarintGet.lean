import Reference.VarintGet

namespace Libp2p.VarintGet

abbrev Word := BitVec 64
abbrev OutputWords := Word × Word

def lowGroup (b : UInt8) : Word :=
  b.toBitVec.zeroExtend 64 &&& 127

def addGroup (b : UInt8) (index : Nat) (value : Word) : Word :=
  value + (lowGroup b <<< (7 * index))

def decoded (index : Nat) (value : Word) (result : Result) : OutputWords :=
  match result with
  | .complete item count =>
    (value + (BitVec.ofNat 64 item <<< (7 * index)), BitVec.ofNat 64 (index + count))
  | .truncated => (0, 0)
  | .malformed => (0, -1)

def loop : Nat → Nat → Word → List UInt8 → OutputWords
  | _, _, _, [] => (0, 0)
  | 0, index, value, b :: rest =>
    if b = 0 then (value, BitVec.ofNat 64 (index + 1))
    else if (b = 128 ∨ b = 129) ∧ rest.isEmpty then (0, 0)
    else (0, -1)
  | slots + 1, index, value, b :: rest =>
    let next := addGroup b index value
    if b.toNat < 128 then (next, BitVec.ofNat 64 (index + 1))
    else loop slots (index + 1) next rest

/-- A caller stages only the readable prefix, separately recording the logical extent. -/
def staged (input : List UInt8) : List UInt8 := input.take 10

def stagedLoop : Nat → Nat → Word → Nat → List UInt8 → OutputWords
  | _, _, _, _, [] => (0, 0)
  | 0, index, value, extent, b :: _ =>
    if b = 0 then (value, BitVec.ofNat 64 (index + 1))
    else if (b = 128 ∨ b = 129) ∧ extent = 1 then (0, 0)
    else (0, -1)
  | slots + 1, index, value, extent, b :: rest =>
    let next := addGroup b index value
    if b.toNat < 128 then (next, BitVec.ofNat 64 (index + 1))
    else stagedLoop slots (index + 1) next (extent - 1) rest

/-- Number of source bytes actually read, independently of accumulator data.
    The tenth byte classification can inspect the extent without a further load. -/
def reads : Nat → List UInt8 → Nat
  | _, [] => 0
  | 0, _ :: _ => 1
  | slots + 1, b :: rest =>
    if b.toNat < 128 then 1 else 1 + reads slots rest

end Libp2p.VarintGet
