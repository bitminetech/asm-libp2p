import Reference.ShellEvent

namespace Libp2p.StreamRemoteFin

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

structure Request where
  flags : Word
  kind : Word
  extent : Nat
  offset : Nat
  count : Nat
  handle : Word

def Request.action (q : Request) : ShellEvent.Request :=
  ⟨q.extent,q.offset,q.count,1,14⟩
def cursor (q : Request) := q.offset + q.count
def room (q : Request) := q.extent - cursor q
def closed (q : Request) := q.flags &&& 64#64 ≠ 0#64
def sent (q : Request) := q.flags &&& 16#64 ≠ 0#64
def reported (q : Request) := q.flags &&& 128#64 ≠ 0#64
def needEOF (q : Request) := q.kind = 3#64 ∧ reported q
def mirror (q : Request) := q.kind < 2#64
def fits (q : Request) := 24 ≤ room q
instance (q : Request) : Decidable (closed q) := by unfold closed; infer_instance
instance (q : Request) : Decidable (sent q) := by unfold sent; infer_instance
instance (q : Request) : Decidable (reported q) := by unfold reported; infer_instance
instance (q : Request) : Decidable (needEOF q) := by unfold needEOF; infer_instance
instance (q : Request) : Decidable (mirror q) := by unfold mirror; infer_instance
instance (q : Request) : Decidable (fits q) := by unfold fits; infer_instance

def status (q : Request) : Word := if closed q then 0 else if needEOF q then ShellEvent.status q.action else 0
def remote (q : Request) := q.flags ||| 64
def marked (q : Request) := if sent q then remote q ||| 256 else remote q
def updated (q : Request) := if mirror q then marked q ||| 8 else marked q
def dest (p : Word) (q : Request) := p + word (cursor q)

def appendEOF {M : Type} (write : M → Word → Word → M) (p : Word) (q : Request) (m : M) :=
  let a := dest p q
  let n := write m (p+16) (word (q.count+24))
  write (write (write n a 24) (a+8) 14) (a+16) q.handle

/-- A first FIN that requires notification commits both changes together. -/
def reference {M : Type} (write : M → Word → Word → M) (stream actions : Word) (q : Request) (m : M) :=
  if closed q then m else
  if needEOF q then
    if fits q then write (appendEOF write actions q m) (stream+24) (updated q) else m
  else write m (stream+24) (updated q)

def route {α : Type} (q : Request)
    (start fresh dead checkKind other both app capacity emit store success failure : List α) :=
  start ++ (if closed q then success else
    fresh ++ (if sent q then dead else []) ++ checkKind ++
      (if q.kind = 3 then app ++
          (if reported q then capacity ++ (if fits q then emit ++ store ++ success else failure)
           else store ++ success)
       else other ++ (if mirror q then both else []) ++ store ++ success))

end Libp2p.StreamRemoteFin
