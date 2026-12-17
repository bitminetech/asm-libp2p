import Reference.ShellLayout
import Reference.ShellWsaStart

namespace Libp2p.ShellInit
open ShellLayout

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev noneSocket : Word := 0xffffffffffffffff
abbrev Write (M : Type) := M → Word → Word → M

def required (p : Params) := contextBytes p.capacity.toNat p.buffer.toNat

inductive Action where
  | invalid
  | short
  | initialize
  deriving DecidableEq

def action (p : Params) (size : Word) : Action :=
  if valid p then if size.toNat < required p then .short else .initialize else .invalid

/-- Only a valid, sufficiently large Windows context invokes WSAStartup. -/
def result (p : Params) (size : Word) (refs : Nat) (startup : Option (BitVec 32)) :
    ShellWsaStart.Result :=
  match action p size with
  | .invalid => ⟨2,0,refs⟩
  | .short => ⟨1,0,refs⟩
  | .initialize =>
    match startup with
    | none => ⟨0,0,refs⟩
    | some rc => ShellWsaStart.reference refs rc

variable {M : Type} (put : Write M)

def slots : Nat → M → Word → M
  | 0, m, _ => m
  | n+1, m, a => slots n (put m a noneSocket) (a + 8)

def header (p : Params) (m : M) (c : Word) : M :=
  let m := put m (c + 8) p.capacity
  let m := put m (c + 16) (rounded p)
  let m := put m (c + 24) (stride p)
  let m := put m (c + 32) 0
  let m := put m (c + 80) pollOffset
  let m := put m (c + 88) (entriesOffset p)
  put m (c + 96) 0

def entryAt (m : M) (a : Word) :=
  put (put (put m a noneSocket) (a + 16) 0) (a + 24) 0

def entries (step : Word) : Nat → M → Word → M
  | 0, m, _ => m
  | n+1, m, a => entries step n (entryAt put m a) (a + step)

/-- Initialize the 4 listening, 4 UDP and 16 pending sockets and all connection
    records. Keep the size, poll storage, handles and send buffers intact. -/
def initialMemory (p : Params) (m : M) (c : Word) : M :=
  let fixed := header put p (slots put 28 m (c + 40)) c
  let data := entries put (stride p) p.capacity.toNat fixed (c + entriesOffset p)
  put data (c + 72) 0

def events {E : Type} (observe : Word → List E) (d : Word) : Nat → Word → List E
  | 0, _ => []
  | n+1, a => observe a ++ events observe d n (a+d)

end Libp2p.ShellInit
