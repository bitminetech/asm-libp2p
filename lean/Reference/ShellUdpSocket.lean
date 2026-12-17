import Reference.ShellPrepare
import Reference.ShellNonblock
import Reference.ShellNoConnreset

namespace Libp2p.ShellUdpSocket

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Code := BitVec 32

inductive Platform | macos | windows deriving DecidableEq

structure Request where
  family : Word
  kind : Word
  protocol : Word
  deriving DecidableEq

def request (os : Platform) (family : Word) : Request :=
  ⟨family,2,if os = .macos then 0 else 17⟩

inductive Owner
  | none
  | caller (socket : Word)
  deriving DecidableEq

structure Outcome where
  result : Word
  owner : Owner
  deriving DecidableEq

def invalid : Word := 0xffffffffffffffff

def failed (err : Code) : Outcome := ⟨-(err.setWidth 64),.none⟩
def ready (handle : Word) : Outcome := ⟨handle,.caller handle⟩

inductive Next
  | lookup (socket : Option Word) (err : Code)
  | configure (handle : Word)
  | close (handle : Word) (saved : Code)
  | done (answer : Outcome)
  deriving DecidableEq

def opened (handle : Word) (err : Code) : Next :=
  if handle = invalid then .lookup none err else .configure handle

def configured (handle : Word) (err : Option Code) : Next :=
  match err with
  | some error => .lookup (some handle) error
  | none => .done (ready handle)

def captured (socket : Option Word) (err : Code) : Next :=
  match socket with
  | some handle => .close handle err
  | none => .done (failed err)

def closed (err : Code) : Next := .done (failed err)

def darwin (handle : Word) (old : ShellPrepare.Options) := ShellPrepare.reference handle old
def winsock (rc err : Code) := ShellNonblock.reference false rc err

def suppression (rc err : Code) := ShellNoConnreset.reference true rc err

end Libp2p.ShellUdpSocket
