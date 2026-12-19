import Reference.CheckEvent

namespace Libp2p.CheckEvent

abbrev Byte := BitVec 8
abbrev word := BitVec.ofNat 64

/-- Byte offsets into the borrowed buffers. An entry supplies the words and
    octets only over the independently accessible extents. -/
structure Input where
  extent : Word
  event : Nat → Word
  octet : Nat → Byte
  state : Nat → Word

def Input.field (q : Input) (off : Nat) := (q.event off).toNat

def Input.size (q : Input) := q.field 0

def Input.kind (q : Input) := q.field 8

def Input.quic (q : Input) := q.state 1520 != 0

def Input.topic (q : Input) (length start : Nat) : Bool :=
  let n := q.field length
  1 ≤ n && n ≤ 256 && start + n ≤ q.size

/-- A protocol proposal is a fixed 136-byte slot. Only the declared name
    bytes participate in the newline check. -/
def clean (q : Input) (off : Nat) : Nat → Bool
  | 0 => true
  | n+1 => q.octet off != 10 && clean q (off+1) n

def proposals (q : Input) (off : Nat) : Nat → Bool
  | 0 => true
  | n+1 =>
    let len := q.field off
    off + 136 ≤ q.size && 1 ≤ len && len ≤ 128 &&
      clean q (off+8) len && proposals q (off+136) n

def padded (n : Nat) := (n + 7) / 8 * 8

def Input.publish (q : Input) : Bool :=
  let idLen := q.field 16
  let topicLen := q.field 56
  let dataLen := q.field 64
  1 ≤ idLen && idLen ≤ 32 && 1 ≤ topicLen && topicLen ≤ 256 &&
    dataLen ≤ (q.state 696).toNat && 72 + padded topicLen + dataLen ≤ q.size

def Input.partialSend (q : Input) : Bool :=
  let topicLen := q.field 24
  let group := q.field 32
  let metadata := q.field 40
  let message := q.field 48
  let limit := (q.state 688).toNat
  1 ≤ topicLen && topicLen ≤ 256 && group ≤ limit && metadata ≤ limit &&
    message ≤ limit && 56 + padded topicLen + padded group + padded metadata + message ≤ q.size

inductive Verdict where
  | accept
  | reject
  | checkAddress
  deriving DecidableEq

def acceptIf (valid : Bool) : Verdict := if valid then .accept else .reject
def addressIf (valid : Bool) : Verdict := if valid then .checkAddress else .reject

/-- Check each record against its fixed layout and its declared fields.
    Lengths and padded sizes use unbounded arithmetic. -/
def body (q : Input) (kind : Nat) : Verdict :=
  match kind with
  | 1 => addressIf (56 ≤ q.size)
  | 2 => .accept
  | 3 => acceptIf (32 ≤ q.size)
  | 4 => acceptIf (32 ≤ q.size && q.field 24 ≤ 65536 && 32 + q.field 24 ≤ q.size)
  | 5 | 6 => acceptIf (32 ≤ q.size)
  | 7 => addressIf (128 ≤ q.size && q.field 56 ≤ 48 && q.field 112 ≤ 1 &&
                    (q.field 112 == 0 || q.quic))
  | 8 => .accept
  | 9 => acceptIf (40 ≤ q.size && 1 ≤ q.field 32 && q.field 32 ≤ 4 &&
                   proposals q 40 (q.field 32))
  | 10 => acceptIf (32 ≤ q.size && 32 + q.field 24 ≤ q.size)
  | 11 | 12 => .accept
  | 13 | 14 => acceptIf (q.topic 16 24)
  | 15 => acceptIf (72 ≤ q.size && q.publish)
  | 16 => acceptIf (64 ≤ q.size && 1 ≤ q.field 24 && q.field 24 ≤ 32)
  | 17 => acceptIf (32 ≤ q.size && 1 ≤ q.field 24 && q.field 24 ≤ 3)
  | 18 => acceptIf (32 ≤ q.size)
  | 19 => acceptIf (160 ≤ q.size && q.topic 16 160)
  | 20 => acceptIf (32 ≤ q.size && q.field 16 ≤ 3 &&
                    (q.field 16 == 0 || q.state 1216 != 0) && q.topic 24 32)
  | 21 => acceptIf (q.topic 16 24)
  | 22 => acceptIf (56 ≤ q.size && q.partialSend)
  | 23 => acceptIf (40 ≤ q.size && 1 ≤ q.field 24 && q.field 24 ≤ 2 && q.topic 32 40)
  | 24 => addressIf (64 ≤ q.size && q.quic && q.size ≤ 65600 &&
                     q.field 56 ≤ 65535 && 64 + q.field 56 ≤ q.size)
  | _ => .reject

def validate (q : Input) : Verdict :=
  if q.extent.toNat < 16 then .reject
  else if q.size > q.extent.toNat then .reject
  else if q.size < 24 then .reject
  else if q.size % 8 ≠ 0 then .reject
  else body q q.kind

def status (q : Input) : Word :=
  match validate q with
  | .accept => 0
  | .reject => 2
  | .checkAddress => CheckAddr.status (q.event 24) (q.event 32)

theorem status_range (q : Input) : status q = 0 ∨ status q = 2 := by
  unfold status
  split <;> simp [CheckAddr.status] <;> exact Classical.em _

end Libp2p.CheckEvent
