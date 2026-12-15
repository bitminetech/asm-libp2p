import Reference.ShellEvent

namespace Libp2p.ConnSendClose

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

structure Request where
  flags : Word
  extent : Nat
  offset : Nat
  count : Nat
  handle : Word

def Request.action (q : Request) : ShellEvent.Request :=
  ⟨q.extent,q.offset,q.count,1,5⟩
def cursor (q : Request) := q.offset + q.count
def room (q : Request) := q.extent - cursor q
def quic (q : Request) := q.flags &&& 1024#64 ≠ 0#64
def fits (q : Request) := 24 ≤ room q
instance (q : Request) : Decidable (quic q) := by unfold quic; infer_instance
instance (q : Request) : Decidable (fits q) := by unfold fits; infer_instance

def status (_ : Request) : Word := 0
def pending (q : Request) := q.flags ||| 512#64
def cleared (q : Request) := q.flags &&& 0xfffffffffffffdff#64
def updated (q : Request) := if quic q then pending q else if fits q then cleared q else pending q
def dest (p : Word) (q : Request) := p + word (cursor q)

def appendClose {M : Type} (write : M → Word → Word → M) (p : Word) (q : Request) (m : M) :=
  let a := dest p q
  let n := write m (p+16) (word (q.count+24))
  write (write (write n a 24) (a+8) 5) (a+16) q.handle

/-- The pending bit retains a CLOSE obligation when the transport or queue
    cannot take it in this invocation. -/
def reference {M : Type} (write : M → Word → Word → M) (conn actions : Word) (q : Request) (m : M) :=
  let out := if quic q then m else if fits q then appendClose write actions q m else m
  write out (conn+8) (updated q)

def route {α : Type} (q : Request) (start check emit defer finish : List α) :=
  start ++ (if quic q then defer else check ++ (if fits q then emit else defer)) ++ finish

end Libp2p.ConnSendClose
