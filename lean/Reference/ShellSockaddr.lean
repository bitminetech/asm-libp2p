import Init.Data.BitVec

namespace Libp2p.ShellSockaddr

inductive Layout where
  | linux | macos | windows
  deriving DecidableEq, Repr

structure AddressValue where
  family : BitVec 64
  port : BitVec 64
  lowIP : BitVec 64
  highIP : BitVec 64

def nativeFamily (layout : Layout) (v6 : Bool) : BitVec 8 :=
  if v6 then
    match layout with
    | .linux => 10
    | .macos => 30
    | .windows => 23
  else 2

def nativeLength (v6 : Bool) : BitVec 64 := if v6 then 28 else 16

def familyPrefix (layout : Layout) (v6 : Bool) : BitVec 16 :=
  if layout = .macos then
    nativeFamily layout v6 ++ (nativeLength v6).setWidth 8
  else
    (nativeFamily layout v6).setWidth 16

def networkPort (port : BitVec 64) : BitVec 16 :=
  port.extractLsb' 0 8 ++ port.extractLsb' 8 8

/-- Four little-endian words containing the native record and zeroed tail room. -/
def recordWords (layout : Layout) (a : AddressValue) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let v6 := a.family == 6
  let headerWord := networkPort a.port ++ familyPrefix layout v6
  if v6 then
    (headerWord.setWidth 64, a.lowIP, a.highIP, 0)
  else
    (a.lowIP.extractLsb' 0 32 ++ headerWord, 0, 0, 0)

def recordByte (layout : Layout) (a : AddressValue) (i : Fin 32) : BitVec 8 :=
  let v6 := a.family == 6
  if i.val < 2 then (familyPrefix layout v6).extractLsb' (8 * i.val) 8
  else if i.val < 4 then (networkPort a.port).extractLsb' (8 * (i.val - 2)) 8
  else if v6 then
    if i.val < 8 then 0
    else if i.val < 16 then a.lowIP.extractLsb' (8 * (i.val - 8)) 8
    else if i.val < 24 then a.highIP.extractLsb' (8 * (i.val - 16)) 8
    else 0
  else
    if i.val < 8 then a.lowIP.extractLsb' (8 * (i.val - 4)) 8 else 0

def resultLength (a : AddressValue) : BitVec 64 := nativeLength (a.family == 6)

end Libp2p.ShellSockaddr
