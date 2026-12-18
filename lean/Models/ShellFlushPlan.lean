import Reference.ShellFlush

namespace Libp2p.ShellFlush
open ShellConnEvent

structure Attempt where
  offset : Nat
  length : Nat
  reply : Reply
  deriving DecidableEq, Repr

/-- Each attempt consumes the exact unreported suffix. The final attempt
    either sends the last byte or reports why sending stopped. -/
inductive Drain (again used : Nat) : Nat → List Attempt → Result → Prop
  | full (atEnd : sent = used) : Drain again used sent [] ⟨0,sent,0⟩
  | stop (more : sent < used) (retry : reply = .accepted 0 ∨ reply = .blocked) :
      Drain again used sent [⟨sent,used-sent,reply⟩] ⟨0,sent,0⟩
  | error (more : sent < used) (valid : 0 < e ∧ e < 2^32 ∧ e ≠ again) :
      Drain again used sent [⟨sent,used-sent,.failed e⟩] ⟨0,sent,e⟩
  | progress (size : n+1 ≤ used-sent)
      (next : Drain again used (sent+(n+1)) rest out) :
      Drain again used sent (⟨sent,used-sent,.accepted (n+1)⟩ :: rest) out

def attempts (send : Service) (used : Nat) : Nat → Nat → List Attempt
  | 0, _ => []
  | fuel+1, sent =>
    if sent = used then []
    else ⟨sent,used-sent,send sent⟩ :: match send sent with
      | .accepted (n+1) => attempts send used fuel (sent+(n+1))
      | _ => []

def plan (q : Request) (used : Nat) (send : Service) :=
  if used = 0 ∨ q.room < 64 then [] else attempts send used used 0

def completions (q : Request) (r : Result) : List Request :=
  (if r.sent = 0 then [] else [sentEvent q r.sent]) ++
  (if r.error = 0 then [] else [closedEvent q r.sent r.error])

def credited (a : Attempt) :=
  match a.reply with
  | .accepted n => n
  | _ => 0

end Libp2p.ShellFlush
