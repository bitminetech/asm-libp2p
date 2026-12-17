import Init

namespace Libp2p.ShellPollWindows

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

structure Request where
  array : Word
  count : Word
  timeout : Word
  deriving DecidableEq

def request (array count timeout : Word) : Request := ⟨array,count,timeout⟩

def Input (op : Request) : Prop :=
  op.count.toNat ≤ 0x7fffffff ∧ op.timeout.toNat ≤ 0x7fffffff ∧
  op.array.toNat % 8 = 0 ∧ op.array.toNat + 16*op.count.toNat ≤ 2^64

def changed (op : Request) (a : Word) : Prop :=
  ∃ i, i < op.count.toNat ∧ (a = op.array+word (16*i+10) ∨ a = op.array+word (16*i+11))

def reported (op : Request) (load : Word → Word) : Nat :=
  ((List.range op.count.toNat).filter fun i =>
    (load (op.array + word (16*i+8)) &&& 0xffff0000) != 0).length

def Answer (op : Request) (rc : BitVec 32) (load : Word → Word) : Prop :=
  rc = 0xffffffff ∨ (rc.getLsbD 31 = false ∧ rc.toNat = reported op load)

structure Result where
  ready : Word
  delay : Option Word
  deriving DecidableEq

def reference (op : Request) (rc : BitVec 32) : Result :=
  if rc.getLsbD 31 then ⟨0,some op.timeout⟩ else ⟨rc.setWidth 64,none⟩

end Libp2p.ShellPollWindows
