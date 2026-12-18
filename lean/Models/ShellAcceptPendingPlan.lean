import Reference.ShellAcceptPending

namespace Libp2p.ShellAcceptPending

def Selected (q : Request) (start n : Nat) : Option Nat → Prop
  | none => ∀ j, start ≤ j → j < start+n → q.slots j ≠ ShellAcceptOne.invalid
  | some i => start ≤ i ∧ i < start+n ∧ q.slots i = ShellAcceptOne.invalid ∧
    ∀ j, start ≤ j → j < i → q.slots j ≠ ShellAcceptOne.invalid

def Reservation (q : Request) :=
  (q.room < 56 → reserve q = none) ∧
  (56 ≤ q.room → Selected q 0 16 (reserve q))

def checkedSlots (q : Request) :=
  if q.room < 56 then 0 else (reserve q).elim 16 (· + 1)

def Bounds (os : ShellSockaddr.Layout) (q : Request) (r : Reply) :=
  q.offset + newCount q (reference os q r) ≤ q.extent ∧
  ∀ a, reference os q r = some a →
    a.slot < 16 ∧ q.slots a.slot = ShellAcceptOne.invalid ∧
    (record a).length * 8 = 56 ∧ a.token = r.result ∧ a.address = address os r

def Effects (os : ShellSockaddr.Layout) (q : Request) (r : Reply) :=
  ((reserve q = none ∨ failed r) → reference os q r = none) ∧
  ∀ a, reference os q r = some a →
    newCount q (some a) = q.count+56 ∧ slotValue q (some a) a.slot = r.result ∧
    ∀ j, j ≠ a.slot → slotValue q (some a) j = q.slots j

def Public (q p : Request) :=
  q.room = p.room ∧ ∀ j, j < 16 →
    (q.slots j = ShellAcceptOne.invalid ↔ p.slots j = ShellAcceptOne.invalid)

def SameSchedule (q : Request) :=
  ∀ p, Public q p → checkedSlots q = checkedSlots p ∧ reserve q = reserve p

end Libp2p.ShellAcceptPending
