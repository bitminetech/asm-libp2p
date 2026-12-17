import Reference.VarintGet

namespace Libp2p.PbNext

open EthLib.Networking.Encoding

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

structure Request where
  offset : Nat
  input : List UInt8

structure Response where
  found : Word
  key : Word
  value : Word
  length : Word
  next : Word
  deriving DecidableEq

def empty : Response := ⟨0,0,0,0,0⟩
def invalid : Response := ⟨-1,0,0,0,0⟩
def scalarResult (key value : Word) (pos : Nat) : Response := ⟨1,key,value,0,word pos⟩

def fixed (key : Word) (pos n : Nat) (rest : List UInt8) : Response :=
  match ByteReader.bytes Protobuf.ProtobufError.truncated n rest with
  | .error _ => invalid
  | .ok (bytes,_) =>
    let v := EthLib.Base.ByteOrder.ofLE bytes.toArray.toVector
    scalarResult key (word v) (pos+n)

def payload (key : Word) (pos : Nat) (rest : List UInt8) : Response :=
  match VarintGet.reference rest with
  | .complete x width =>
    let start := pos + width
    if key &&& 7 = 0 then scalarResult key (word x) start
    else if x ≤ rest.length - width then ⟨1,key,word start,word x,word (start+x)⟩
    else invalid
  | _ => invalid

/-- The transport rejects field zero and accepts every positive field
that fits its signed-range varint reader, including unknown extensions. -/
def field (key : Word) (pos : Nat) (rest : List UInt8) : Response :=
  let wire := key &&& 7
  if key < 8 then invalid
  else if wire = 0 ∨ wire = 2 then payload key pos rest
  else if wire = 1 then fixed key pos 8 rest
  else if wire = 5 then fixed key pos 4 rest
  else invalid

def reference (q : Request) : Response :=
  if q.input = [] then empty else
    match VarintGet.reference q.input with
    | .complete key width => field (word key) width (q.input.drop width)
    | _ => invalid

end Libp2p.PbNext
