import Reference.ShellWsaEnd

namespace Libp2p.ShellClose

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev noneSocket : Word := 0xffffffffffffffff
abbrev Write (M : Type) := M → Word → Word → M

/-- The fixed table contains four listeners, four UDP sockets and sixteen
    pending accepts. The four words between listener and UDP storage are
    metadata, never descriptors. Connections use the nonzero entry stride. -/
def advance (p step : Word) (remaining : Nat) : Word :=
  if step = 0 then
    if remaining = 21 then p + 8 + 32 else p + 8
  else p + step

def sockets (load : Word → Word) (step : Word) : Nat → Word → List Word
  | 0, _ => []
  | n+1, p => load p :: sockets load step n (advance p step (n+1))

def released (fds : List Word) := fds.filter (· != noneSocket)

variable {M : Type} (put : Write M)

def counts (m : M) (c : Word) := put (put m (c+32) 0) (c+96) 0

def invalidate (step : Word) (m : M) (p : Word) :=
  if step = 0 then put m p noneSocket
  else put (put m p noneSocket) (p+16) 0

def clear (step : Word) : Nat → M → Word → M
  | 0, m, _ => m
  | n+1, m, p => clear step n (invalidate put step m p) (advance p step (n+1))

def closed (m : M) (c stride entries : Word) (capacity : Nat) :=
  let fixed := clear put 0 24 (counts put m c) (c+40)
  clear put stride capacity fixed (c+entries)

/-- Socket disposal has committed before Windows cleanup. A failed cleanup
    retains the reference and the caller can close this context again. -/
def cleanup (started : Word) (refs : Nat) (rc : Option (BitVec 32)) :=
  match rc with
  | none => ShellWsaEnd.Result.mk 0 started refs
  | some result => ShellWsaEnd.reference refs result

end Libp2p.ShellClose
