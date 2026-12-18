import Reference.ShellAddress

namespace Libp2p.ShellUdpRead
open ShellSockaddr (AddressValue Layout)

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

structure Request where
  extent : Nat
  offset : Nat
  count : Nat
  index : Nat
  socket : Word

def Request.cursor (q : Request) := q.offset + q.count
def Request.room (q : Request) := q.extent - q.cursor

structure Valid (q : Request) : Prop where
  header : q.offset = 24
  whole : q.count % 8 = 0
  bounded : q.cursor ≤ q.extent
  limit : q.extent < 2^64
  slot : q.index < 4
  live : q.socket ≠ 0xffffffffffffffff

/-- Service data describes the bytes actually copied. A failed receive
    can leave a partial datagram in unused output space. -/
structure Reply where
  bytes : List (BitVec 8)
  sender : Option ShellAddress.NativeValue

abbrev Service := Nat → Reply

def Permitted (read : Service) := ∀ cursor, (read cursor).bytes.length ≤ 2048

def size (n : Nat) := 64 + ((n+7)/8)*8

def advance (q : Request) (n : Nat) : Request :=
  {q with count := q.count + size n}

def senderAddress (os : Layout) (packet : Reply) :=
  packet.sender.bind (ShellAddress.reference os)

inductive Drain where
  | full
  | stopped (r : Reply)
  | received (r : Reply) (addr : AddressValue) (rest : Drain)

def collect (os : Layout) (read : Service) : Nat → Request → Drain
  | 0, _ => .full
  | fuel+1, q =>
    if q.room < 2112 then .full
    else
      let r := read q.cursor
      match senderAddress os r with
      | none => .stopped r
      | some a => .received r a (collect os read fuel (advance q r.bytes.length))

def reference (os : Layout) (q : Request) (read : Service) :=
  collect os read (q.room / 64) q

def record (q : Request) (a : AddressValue) (n : Nat) : List Word :=
  [word (size n), 24, word q.index, a.family, a.port, a.lowIP, a.highIP, word n]

def finalRequest : Drain → Request → Request
  | .received r _ rest, q => finalRequest rest (advance q r.bytes.length)
  | _, q => q

def attempts : Drain → Nat
  | .full => 0
  | .stopped _ => 1
  | .received _ _ rest => attempts rest + 1

end Libp2p.ShellUdpRead
