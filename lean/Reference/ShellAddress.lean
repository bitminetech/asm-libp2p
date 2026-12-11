import Reference.ShellSockaddr

namespace Libp2p.ShellAddress

open ShellSockaddr (AddressValue Layout familyPrefix)

/-- Native fields after the caller grants access to the required bytes. The
    endian conventions are expressed as little-endian machine reads. -/
structure NativeValue where
  extent : BitVec 32
  header : BitVec 16
  port : BitVec 16
  ipv4 : BitVec 32
  low : BitVec 64
  high : BitVec 64
  deriving DecidableEq, Repr

def hasIPv4Extent (source : NativeValue) : Bool := source.extent == 16
def hasIPv6Extent (source : NativeValue) : Bool := source.extent == 28

def validIPv4 (layout : Layout) (source : NativeValue) : Bool :=
  hasIPv4Extent source && source.header == familyPrefix layout false

def validIPv6 (layout : Layout) (source : NativeValue) : Bool :=
  hasIPv6Extent source && source.header == familyPrefix layout true

def isMapped (source : NativeValue) : Bool :=
  source.low == 0 && source.high.setWidth 32 == 0xffff0000

def portablePort (port : BitVec 16) : BitVec 64 :=
  (ShellSockaddr.networkPort (port.setWidth 64)).setWidth 64

def ipv4Address (source : NativeValue) (ip : BitVec 32) : AddressValue :=
  ⟨4, portablePort source.port, ip.setWidth 64, 0⟩

def ipv6Address (source : NativeValue) : AddressValue :=
  if isMapped source then ipv4Address source ((source.high >>> 32).setWidth 32)
  else ⟨6, portablePort source.port, source.low, source.high⟩

def reference (layout : Layout) (source : NativeValue) : Option AddressValue :=
  if validIPv4 layout source then some (ipv4Address source source.ipv4)
  else if validIPv6 layout source then some (ipv6Address source)
  else none

inductive PathKind
  | invalidExtent | invalidIPv4 | invalidIPv6 | ipv4 | ipv6Nonzero | ipv6Other | mapped
  deriving DecidableEq, Repr

def classify (layout : Layout) (source : NativeValue) : PathKind :=
  if hasIPv4Extent source then
    if validIPv4 layout source then .ipv4 else .invalidIPv4
  else if hasIPv6Extent source then
    if validIPv6 layout source then
      if source.low != 0 then .ipv6Nonzero
      else if isMapped source then .mapped else .ipv6Other
    else .invalidIPv6
  else .invalidExtent

def status (decoded : Option AddressValue) : BitVec 64 :=
  if decoded.isSome then 0 else 2

end Libp2p.ShellAddress
