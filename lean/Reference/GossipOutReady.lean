import Reference.GSSendSub
import Reference.GSSendExt

namespace Libp2p.GossipOutReady

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

structure Entry where
  used : Bool
  sub : GSSendSub.Request

structure Request where
  start : Word
  peer : Word
  flags : Word
  protocol : Nat
  v12 : Bool
  v13 : Bool
  ext : GSSendExt.Request
  size : Nat
  rows : List Entry

def mask (q : Request) : Word :=
  if q.protocol < q.v12.toNat + q.v13.toNat then 14 else 6
def advertise (q : Request) := GSSendSub.flag (q.protocol == 0 && q.v13)
def decision (x : Entry) := GSSendSub.flag x.used &&& x.sub.flags

def mark {M : Type} (write : M → Word → Word → M) (p frame : Word) (q : Request) (m : M) :=
  write (write m (frame+88) q.peer) (p+q.peer+72) (q.flags ||| mask q)

def prepare {M : Type} (write : M → Word → Word → M) (frame cursor : Word)
    (x : Entry) (xs : List Entry) (m : M) :=
  let m := write m (frame+96) cursor
  let m := write m (frame+24) (cursor+456)
  let m := write m (frame+32) (word xs.length)
  let m := write m (frame+88) (word x.sub.push.peer)
  let m := write m (frame+104) 1
  let m := write m (frame+112) (GSSendSub.flag (GSSendSub.wants x.sub))
  write m (frame+120) (GSSendSub.flag (GSSendSub.sends x.sub))

/-- Visit occupied subscriptions in table order, including after a failed enqueue. -/
def scan {M : Type} (write : M → Word → Word → M) (send : Entry → M → M) (frame : Word) :
    Word → List Entry → M → M
  | _, [], m => m
  | cursor, x::xs, m =>
    let m := prepare write frame cursor x xs m
    scan write send frame (cursor+456) xs (if decision x = 0 then m else send x m)

def reference {M : Type} (write : M → Word → Word → M) (extend : M → M)
    (send : Entry → M → M) (p frame : Word) (q : Request) (m : M) :=
  let n := mark write p frame q m
  scan write send frame q.start q.rows (if advertise q = 0 then n else extend n)

end Libp2p.GossipOutReady
