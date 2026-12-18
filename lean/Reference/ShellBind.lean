import Reference.ShellAddress
import Reference.ShellUdpSocket

namespace Libp2p.ShellBind

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Layout := ShellSockaddr.Layout

structure Request where
  count : Nat
  address : ShellSockaddr.AddressValue
  errnoCell : Word

structure Valid (q : Request) : Prop where
  bound : q.count ≤ 4
  family : q.address.family = 4 ∨ q.address.family = 6
  port : q.address.port.toNat < 65536

def family (os : Layout) (q : Request) : Word :=
  (ShellSockaddr.nativeFamily os (q.address.family == 6)).setWidth 64

def invalid (os : Layout) : Word := if os = .windows then 10022 else 22

inductive Setting
  | v6Only | recvBuffer | sendBuffer
  deriving DecidableEq, Repr

def options (q : Request) : List Setting :=
  (if q.address.family = 6 then [.v6Only] else []) ++ [.recvBuffer, .sendBuffer]

def requested : Setting → Word
  | .v6Only => 1
  | _ => 4194304

inductive Response
  | openError (error : Word)
  | bindError (fd error : Word)
  | nameError (fd error : Word)
  | bound (fd : Word) (localAddress : ShellAddress.NativeValue)

inductive Resource
  | unchanged
  | close (fd : Word)
  | install (slot : Nat) (fd : Word)
  deriving DecidableEq

structure Outcome where
  error : Word
  slot : Word
  address : ShellSockaddr.AddressValue
  resource : Resource

def zeroAddress : ShellSockaddr.AddressValue := ⟨0,0,0,0⟩

def failure (err : Word) (resource : Resource) : Outcome := ⟨err,0,zeroAddress,resource⟩

def reference (os : Layout) (q : Request) (response : Response) : Outcome :=
  if 4 ≤ q.count then failure (invalid os) .unchanged else
    match response with
    | .openError err => failure err .unchanged
    | .bindError fd err | .nameError fd err => failure err (.close fd)
    | .bound fd native =>
      ⟨0,word q.count,(ShellAddress.reference os native).getD zeroAddress,.install q.count fd⟩

def resultWords (out : Outcome) : List Word :=
  [out.error,out.slot,out.address.family,out.address.port,out.address.lowIP,out.address.highIP]

def newCount (q : Request) (out : Outcome) :=
  match out.resource with
  | .install _ _ => q.count+1
  | _ => q.count

end Libp2p.ShellBind
