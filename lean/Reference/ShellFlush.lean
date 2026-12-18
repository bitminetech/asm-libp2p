import Reference.ShellDrop
import Reference.ShellMove

namespace Libp2p.ShellFlush
open ShellConnEvent

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

/-- A reply describes a single send of the remaining suffix. A zero count
    and a would-block indication both leave that suffix pending. -/
inductive Reply
  | accepted (n : Nat)
  | blocked
  | failed (errno : Nat)
  deriving DecidableEq, Repr

abbrev Service := Nat → Reply

def ValidReply (again remaining : Nat) : Reply → Prop
  | .accepted n => n ≤ remaining
  | .blocked => True
  | .failed e => 0 < e ∧ e < 2^32 ∧ e ≠ again

def Permitted (again used : Nat) (send : Service) :=
  ∀ sent, sent < used → ValidReply again (used-sent) (send sent)

structure Result where
  status : Word
  sent : Nat
  error : Nat
  deriving DecidableEq, Repr

def pump (send : Service) (used : Nat) : Nat → Nat → Result
  | 0, sent => ⟨0,sent,0⟩
  | fuel+1, sent =>
    if sent = used then ⟨0,sent,0⟩
    else match send sent with
    | .accepted 0 | .blocked => ⟨0,sent,0⟩
    | .failed e => ⟨0,sent,e⟩
    | .accepted (n+1) => pump send used fuel (sent+(n+1))

def reference (q : Request) (used : Nat) (send : Service) : Result :=
  if used = 0 then ⟨0,0,0⟩
  else if q.room < 64 then ⟨1,0,0⟩
  else pump send used used 0

def sentEvent (q : Request) (n : Nat) : Request :=
  { q with kind := 5, value := word n }

def closedEvent (q : Request) (n e : Nat) : Request :=
  { q with kind := 6, value := word e, count := q.count + (if n = 0 then 0 else 32) }

/-- Compaction preserves all bytes beyond the copied suffix. A fatal send
    skips compaction and retires the entry after reporting any progress. -/
def finish {M : Type} (put : M → Word → Word → M) (compact : M → Nat → M)
    (entry events : Word) (q : Request) (used : Nat) (r : Result) (m : M) :=
  let data := if r.sent = 0 ∨ r.error ≠ 0 then m
              else put (compact m r.sent) (entry+24) (word (used-r.sent))
  let recorded := if r.sent = 0 then data
                  else appendRecord put events (sentEvent q r.sent) data
  if r.error = 0 then recorded
  else ShellDrop.commit put entry events (closedEvent q r.sent r.error) recorded

def released (l : ShellDrop.Lease) (r : Result) :=
  if r.error = 0 then [] else [l.socket]

end Libp2p.ShellFlush
