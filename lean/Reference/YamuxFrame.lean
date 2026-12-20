import EthLib.Networking.Libp2p.Yamux
import Reference.YamuxStream
import Reference.MuxEndFrame
import Reference.MuxError

namespace Libp2p.YamuxFrame

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Byte := BitVec 8

structure Request where
  first : Word
  second : Word
  error : MuxError.Request
  stream : YamuxStream.Request
  finish : MuxEndFrame.Request
  sent : Word
  receive : Word
  count : Word
  low : Word
  high : Word

def Request.extent (q : Request) := q.error.extent
def Request.capacity (q : Request) := q.error.capacity
def offset (q : Request) := MuxError.offset q.error
def octet (w : Word) (n : Nat) := (w >>> n) &&& 255
def putByte (w b : Word) := (w <<< 8) ||| b
def version (q : Request) := q.first &&& 255
def kind (q : Request) := octet q.first 8
def flags (q : Request) := putByte (octet q.first 16) (octet q.first 24)
def wire (q : Request) :=
  putByte (putByte (putByte (octet q.first 32) (octet q.first 40)) (octet q.first 48)) (q.first >>> 56)
def amount (q : Request) :=
  putByte (putByte (putByte (q.second &&& 255) (octet q.second 8)) (octet q.second 16)) (octet q.second 24)

open EthLib.Networking.Libp2p.Yamux in
def pingKind := word Kind.ping.toUInt8.toNat
open EthLib.Networking.Libp2p.Yamux in
def synBit := word syn.toNat

def lookup (q : Request) := YamuxStream.answer q.stream
def index (q : Request) := word (StreamIndex.slotIndex q.stream.stream.streams.offset (lookup q).toNat)
def side (q : Request) := 1 - (flags q &&& synBit)

structure Effects (M : Type) where
  store : M → Word → Word → M
  select : YamuxStream.Request → M → M
  finish : MuxEndFrame.Request → M → M
  fail : MuxError.Request → M → M

def packed (w v : Word) (upper : Bool) :=
  if upper then ((w <<< 32) >>> 32) ||| (v <<< 32) else ((w >>> 32) <<< 32) ||| v

def ping {M : Type} (e : Effects M) (p : Word) (q : Request) (m : M) :=
  if flags q &&& synBit = 0 ∨ 4 ≤ q.count.toNat then m else
  let n := if q.count.toNat < 2 then e.store m (p+1504) (packed q.low (amount q) (q.count != 0))
           else e.store m (p+1512) (packed q.high (amount q) (q.count != 2))
  e.store n (p+1496) (q.count+1)

def selected {M : Type} (e : Effects M) (state : Word) (q : Request) (m : M) :=
  let p := state + word (offset q)
  let n := e.store m (p+1480) (flags q)
  if lookup q = 0 then
    let n := e.store n (p+1464) (-1)
    if kind q = 0 then e.store n (p+1472) (amount q) else n
  else
    let n := e.store n (p+1464) (index q)
    if kind q = 0 then
      if q.receive < amount q then e.fail q.error n else
      let n := e.store n (p+1472) (amount q)
      if amount q = 0 then e.finish q.finish n else n
    else e.finish q.finish (e.store n (state+lookup q+64) (q.sent+amount q))

/-- Interpret the first twelve bytes in network order. GO_AWAY and protocol
    violations both close the connection with reason CLOSED. -/
def reference {M : Type} (e : Effects M) (state : Word) (q : Request) (m : M) : Word × M :=
  (0, if version q ≠ 0 then e.fail q.error m else
    if kind q = pingKind then ping e (state+word (offset q)) q m else
    if pingKind ≤ kind q ∨ wire q = 0 then e.fail q.error m else
    let n := e.select q.stream m
    if lookup q = -1 then e.fail q.error n else selected e state q n)

end Libp2p.YamuxFrame
