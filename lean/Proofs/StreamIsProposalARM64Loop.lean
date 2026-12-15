import Proofs.ShellAddressARM64Steps
import Proofs.StreamIsProposalARM64Frame
import Proofs.StreamIsProposalReference
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.StreamIsProposal.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry write8_allPerm write64_outside)
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 6000

structure Ready (base : Word) (s : State) (m : Memory) : Prop where
  code : HasImage base m
  grants : ∀ a n, m.canWrite a n = s.mem.canWrite a n
  outside : ∀ a, ¬Contains (s.readReg64 .x2) 8 a → m.cells a = s.mem.cells a
  perms : ∀ a, m.perm a = s.mem.perm a

open Libp2p.VarintLength.ARM64 (write8_perm)
theorem Ready.update {base : Word} {s : State} {q : Request} {m n : Memory}
    (r : Ready base s m) (b : CallBoundary base s q)
    (unchanged : ∀ a, ¬Contains (s.readReg64 .x2) 8 a → n.cells a = m.cells a)
    (grant : ∀ a k, n.canWrite a k = m.canWrite a k)
    (perm : ∀ a, n.perm a = m.perm a) : Ready base s n := by
  refine ⟨image_transport r.code ?_, fun a k => (grant a k).trans (r.grants a k),
    fun a h => (unchanged a h).trans (r.outside a h), fun a => (perm a).trans (r.perms a)⟩
  intro j
  exact unchanged _ (fun inside => (b.separate _ inside).1 ⟨j,rfl⟩)

theorem Ready.size {base : Word} {s : State} {q : Request} {m : Memory}
    (r : Ready base s m) (b : CallBoundary base s q) (v : Word) :
    Ready base s (m.write64 (s.readReg64 .x2) v) := by
  apply r.update b
  · intro a outside
    exact write64_outside _ _ _ _ (fun i eq => outside ⟨⟨i.val,by omega⟩,eq⟩)
  · intro a k
    simp only [Memory.canWrite, Memory.write64, write8_allPerm]
  · intro a
    simp only [Memory.write64, write8_perm]

theorem compare_z (a b : BitVec 64) : (compareFlags a b).z = (a == b) := by
  have result : (AddWithCarry64 a (~~~b) true).1 = a - b := by
    change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
    rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
    change 1#64 + (~~~b + a) = _
    rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), ← BitVec.neg_eq_not_add,
      BitVec.add_comm, ← BitVec.sub_eq_add_neg]
  change ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  rw [result]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]



theorem flags_adv (s : State) (f : PState) : (s.setPState f).advancePC.pstate = f := rfl


def byteSites (xs ys : Bytes) : List Nat :=
  comparePath [12, 13] (fun _ _ => [14, 15, 16, 17, 18, 19]) [20, 21] 0 0 xs ys

structure BytesAt (b : Word) (s : State) (q : Request) (t : State) (j : Nat) : Prop where
  pc : t.pc = b + 48#64
  live : t.status = .Running
  mem : t.mem = s.mem
  out : t.readReg64 .x2 = (s.readReg64 .x2)
  link : t.readReg64 .lr = (s.readReg64 .lr)
  cursor : t.readReg64 .x3 = (s.readReg64 .x0)
  count : t.readReg64 .x5 = BitVec.ofNat 64 q.count
  data : t.readReg64 .x6 = (proposal (s.readReg64 .x1) q)
  flag : t.readReg64 .x7 = 1#64
  pos : t.readReg64 .x9 = BitVec.ofNat 64 j

structure Miss (b : Word) (s : State) (t : State) : Prop where
  pc : t.pc = b + 88#64
  live : t.status = .Running
  mem : t.mem = s.mem
  out : t.readReg64 .x2 = (s.readReg64 .x2)
  link : t.readReg64 .lr = (s.readReg64 .lr)

structure Found (b : Word) (s : State) (value : Word) (t : State) : Prop where
  pc : t.pc = b + 92#64
  live : t.status = .Running
  mem : t.mem = s.mem
  out : t.readReg64 .x2 = (s.readReg64 .x2)
  link : t.readReg64 .lr = (s.readReg64 .lr)
  valueAt : t.readReg64 .x7 = value

theorem allEqual {b : Word} {s t : State} {q : Request} {j : Nat}
    (entry : CallBoundary b s q) (inv : BytesAt b s q t j)
    (last : j = q.count) :
    let path := [12, 13]
    let _p := (s.readReg64 .x0)
    Located b t path ∧ Found b s 1#64 (roll t path) ∧
    observePath t path = [(b+48,[]),(b+52,[])] := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Found.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, compare_z, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.link, inv.cursor, inv.count, inv.data, inv.flag, inv.pos, last]

theorem equalByte {b : Word} {s t : State} {q : Request} {j : Nat}
    (entry : CallBoundary b s q) (inv : BytesAt b s q t j)
    {x y : BitVec 8} (bound : j < q.count) (small : j < q.entry.length)
    (left : s.mem.read8 ((proposal (s.readReg64 .x1) q) + BitVec.ofNat 64 j) = x)
    (right : s.mem.read8 ((s.readReg64 .x0) + 8#64 + BitVec.ofNat 64 j) = y)
    (matchByte : x = y) :
    let path := [12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
    let p := (s.readReg64 .x0)
    let l := (proposal (s.readReg64 .x1) q) + BitVec.ofNat 64 j
    let r := p + 8#64 + BitVec.ofNat 64 j
    Located b t path ∧ BytesAt b s q (roll t path) (j+1) ∧
    observePath t path = [(b+48,[]),(b+52,[]),(b+56,[]),(b+60,[]),(b+64,[.read l 1]),(b+68,[.read r 1]),(b+72,[]),
     (b+76,[]),(b+80,[]),(b+84,[])] := by
  have ne : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 q.count :=
    mt (eq_word (by have := count_bound entry.valid; omega)
      (by have := count_bound entry.valid; omega)).mp (by omega)
  have leftOk := entry.input j bound
  have rightOk := entry.row j small
  simp at rightOk
  rw [BitVec.add_assoc, BitVec.add_comm (8#64)] at rightOk
  rw [BitVec.add_assoc, BitVec.add_comm (8#64)] at right
  have sameByte : x.setWidth 64 = y.setWidth 64 := by
    rw [matchByte]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply BytesAt.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, compare_z, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.link, inv.cursor, inv.count, inv.data, inv.flag, inv.pos, ne, left, right, leftOk, rightOk, sameByte, BitVec.ofNat_add, BitVec.add_comm (8#64) (BitVec.ofNat 64 j)]

theorem differentByte {b : Word} {s t : State} {q : Request} {j : Nat}
    (entry : CallBoundary b s q) (inv : BytesAt b s q t j)
    {x y : BitVec 8} (bound : j < q.count) (small : j < q.entry.length)
    (left : s.mem.read8 ((proposal (s.readReg64 .x1) q) + BitVec.ofNat 64 j) = x)
    (right : s.mem.read8 ((s.readReg64 .x0) + 8#64 + BitVec.ofNat 64 j) = y)
    (matchByte : x ≠ y) :
    let path := [12, 13, 14, 15, 16, 17, 18, 19]
    let p := (s.readReg64 .x0)
    let l := (proposal (s.readReg64 .x1) q) + BitVec.ofNat 64 j
    let r := p + 8#64 + BitVec.ofNat 64 j
    Located b t path ∧ Miss b s (roll t path) ∧
    observePath t path = [(b+48,[]),(b+52,[]),(b+56,[]),(b+60,[]),(b+64,[.read l 1]),(b+68,[.read r 1]),(b+72,[]),
     (b+76,[])] := by
  have ne : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 q.count :=
    mt (eq_word (by have := count_bound entry.valid; omega)
      (by have := count_bound entry.valid; omega)).mp (by omega)
  have leftOk := entry.input j bound
  have rightOk := entry.row j small
  simp at rightOk
  rw [BitVec.add_assoc, BitVec.add_comm (8#64)] at rightOk
  rw [BitVec.add_assoc, BitVec.add_comm (8#64)] at right
  have sameByte : x.setWidth 64 ≠ y.setWidth 64 := by
    intro h; exact matchByte (BitVec.eq_of_toNat_eq (by have a := congrArg BitVec.toNat h; simp only [BitVec.toNat_setWidth] at a; omega))
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Miss.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, compare_z, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.link, inv.cursor, inv.count, inv.data, inv.flag, inv.pos, ne, left, right, leftOk, rightOk, sameByte, BitVec.ofNat_add, BitVec.add_comm (8#64) (BitVec.ofNat 64 j)]

end Libp2p.StreamIsProposal.ARM64
