import Init.Data.BitVec

namespace Libp2p.ShellRoom

structure Header where
  size : BitVec 64
  offset : BitVec 64
  count : BitVec 64

def reference (h : Header) : BitVec 64 :=
  BitVec.ofNat 64 (h.size.toNat - h.offset.toNat - h.count.toNat)

def saturatingSub (x y : BitVec 64) : BitVec 64 :=
  if x < y then 0 else x - y

def InBytes (a p : BitVec 64) (n : Nat) : Prop :=
  ∃ i : Fin n, a = p + BitVec.ofNat 64 i.val

end Libp2p.ShellRoom
