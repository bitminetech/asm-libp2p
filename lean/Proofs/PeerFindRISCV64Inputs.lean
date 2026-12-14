import Proofs.PeerFindRISCV64Stack

noncomputable section
namespace Libp2p.PeerFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open Copy.RISCV64 (Event DataAccess)

open Copy.RISCV64 (Peer applyPeers applyPeers_regs)
open ByteComparison.RISCV64 (Within)
set_option maxRecDepth 6000

variable {l : Layout} {initial s : Machine} {sp : Address}


open ByteEquality.RISCV64 (snapshot descriptorWord)
open ByteComparison.RISCV64 (outcome outcomeOf readJob)

def PrivateInput (l : Layout) (a : Address) (n : Nat) : Prop :=
  ∀ i < n, ∀ r ∈ l.writes, ∀ b, r.Contains b → l.p.physical b ≠ l.p.physical (a + BitVec.ofNat 64 i)

structure Field (l : Layout) (initial : Machine) (a : Address) (n : Nat)
    (value : BitVec (8*n)) : Prop where
  grant : ReadGrant l initial a n
  apart : PrivateInput l a n
  valueAt : mappedBytes (l.p.view initial) a n = value

structure Identifier (l : Layout) (initial : Machine) (a : Address) (id : PeerID) : Prop where
  aligned : a.toNat % 8 = 0
  valid : a.toNat + 48 ≤ 2^64
  apart : PrivateInput l a 48
  valueAt : snapshot l.p initial a 48 = id.bytes

theorem Field.kept {a : Address} {n : Nat} {value : BitVec (8*n)} (h : Field l initial a n value)
    (frame : Frame l.p l.writes initial s) : mappedBytes (l.p.view s) a n = value :=
  (ByteComparison.RISCV64.mapped_equal n fun i hi => frame.view_outside _ (h.apart i hi)).trans h.valueAt

theorem Identifier.kept {a : Address} {id : PeerID} (h : Identifier l initial a id)
    (frame : Frame l.p l.writes initial s) : snapshot l.p s a 48 = id.bytes := by
  refine Eq.trans ?_ h.valueAt
  have same : (fun i : Fin 48 => UInt8.ofBitVec (ByteEquality.RISCV64.byteAt l.p s a i.val)) =
      (fun i : Fin 48 => UInt8.ofBitVec (ByteEquality.RISCV64.byteAt l.p initial a i.val)) := by
    funext i
    exact congrArg UInt8.ofBitVec (frame.view_outside _ (h.apart i.val i.isLt))
  exact congrArg (fun f : Fin 48 → UInt8 => ByteArray.mk (Array.ofFn f)) same

def idLength (x : PeerID) := BitVec.ofNat 64 x.length

theorem idLength_nat (x : PeerID) : (idLength x).toNat = x.length := by
  have fits := x.lengthFits
  unfold idExtent at fits
  exact Nat.mod_eq_of_lt (by omega : x.length < 2^64)

def descriptor (x y : PeerID) : ByteComparison.RISCV64.Descriptor :=
  ⟨⟨48,0,48,0,idLength x⟩,idLength y⟩

def JobReady (l : Layout) (s : Machine) (sp : Address) (x y : PeerID) : Prop :=
  wordAt l s (slot sp 14) = 48 ∧ wordAt l s (slot sp 15) = 0 ∧
  wordAt l s (slot sp 16) = 48 ∧ wordAt l s (slot sp 17) = 0 ∧
  wordAt l s (slot sp 18) = idLength x ∧ wordAt l s (slot sp 19) = idLength y

theorem descriptorWord_slot (l : Layout) (s : Machine) (sp : Address) (off : BitVec 12)
    (k : Nat) (eq : BitVec.ofNat 64 (8*14) + off.signExtend 64 = BitVec.ofNat 64 (8*k)) :
    descriptorWord l.p s (slot sp 14) off = wordAt l s (slot sp k) := by
  have addr : slot sp 14 + sign_extend (m := 64) off = slot sp k := by
    unfold slot
    rw [BitVec.add_assoc]
    exact congrArg (sp + ·) eq
  unfold descriptorWord
  rw [addr]
  change (wordAt l s (slot sp k)).signExtend 64 = _
  simp

theorem JobReady.decoded {x y : PeerID} (h : JobReady l s sp x y) :
    readJob l.p s (slot sp 14) = descriptor x y := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  unfold readJob ByteEquality.RISCV64.readJob
  rw [descriptorWord_slot l s sp 0 14 rfl,
    descriptorWord_slot l s sp 8 15 rfl,
    descriptorWord_slot l s sp 16 16 rfl,
    descriptorWord_slot l s sp 24 17 rfl,
    descriptorWord_slot l s sp 32 18 rfl,
    descriptorWord_slot l s sp 40 19 rfl,a,b,c,d,e,f]
  rfl

private theorem evaluate_congr (job job' : ByteComparison.Job) (same : job = job')
    (l r l' r' : ByteArray) (el : l = l') (er : r = r')
    (hl : l.size = job.leftExtent) (hr : r.size = job.rightExtent)
    (hl' : l'.size = job'.leftExtent) (hr' : r'.size = job'.rightExtent) :
    ByteComparison.evaluate job l r hl hr = ByteComparison.evaluate job' l' r' hl' hr' := by
  cases same
  cases el
  cases er
  rfl

theorem compare_reference {left right : Address} {x y : PeerID}
    (a : Identifier l initial left x) (b : Identifier l initial right y)
    (frame : Frame l.p l.writes initial s) (h : JobReady l s sp x y) :
    outcome l.p s (slot sp 14) left right = some (equalID x y) := by
  unfold outcome
  rw [h.decoded]
  have job : (descriptor x y).toJob =
      { leftExtent := idExtent, rightExtent := idExtent, leftOffset := 0, rightOffset := 0
        count := x.length, rightLength := y.length } := by
    simp only [descriptor,ByteComparison.RISCV64.Descriptor.toJob,
      ByteEquality.RISCV64.Descriptor.toJob,idLength_nat]
    rfl
  unfold outcomeOf
  exact (evaluate_congr _ _ job _ _ _ _ (a.kept frame) (b.kept frame) _ _
    x.sizeFits y.sizeFits).trans (comparator x y)

#print axioms compare_reference

end Libp2p.PeerFind.RISCV64
