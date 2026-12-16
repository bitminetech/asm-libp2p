import Proofs.ShellAddressARM64Steps
import Proofs.DontwantARM64Frame
import Proofs.DontwantReference
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.Dontwant.ARM64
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
  exact unchanged _ (fun inside => (b.separate _ (by obtain ⟨k,h⟩ := inside; exact ⟨⟨k.val,by omega⟩,h⟩)).1 ⟨j,rfl⟩)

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

private theorem compare_z (a b : BitVec 64) : (compareFlags a b).z = (a == b) := by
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
  comparePath [20, 21] (fun _ _ => [22, 23, 24, 25, 26, 27]) [28, 29] 0 0 xs ys

def loopSites (q : Request) (rows : List Entry) : List Nat :=
  scan q 0 [11, 33, 34] (fun _ => [11, 12, 13, 14]) (fun _ => [15, 16, 17, 18]) [19] [20, 21]
    (fun _ _ => [22, 23, 24, 25, 26, 27]) [28, 29] [30, 31, 32] [35] (fun _ => 0) 0 rows

structure Invariant (b : Word) (s : State) (q : Request) (t : State) (i : Nat) : Prop where
  pc : t.pc = b + 44#64
  live : t.status = .Running
  mem : t.mem = s.mem
  out : t.readReg64 .x2 = (s.readReg64 .x2)
  link : t.readReg64 .lr = (s.readReg64 .lr)
  count : t.readReg64 .x5 = BitVec.ofNat 64 q.count
  data : t.readReg64 .x6 = proposal (s.readReg64 .x1) q
  slot : t.readReg64 .x12 = BitVec.ofNat 64 (q.entries.length-i)
  now : t.readReg64 .x14 = q.now
  ttl : t.readReg64 .x15 = q.ttl
  cursor : t.readReg64 .x3 = record (s.readReg64 .x0) q i

structure BytesAt (b : Word) (s : State) (q : Request) (t : State) (i j : Nat) : Prop where
  pc : t.pc = b + 80#64
  live : t.status = .Running
  mem : t.mem = s.mem
  out : t.readReg64 .x2 = (s.readReg64 .x2)
  link : t.readReg64 .lr = (s.readReg64 .lr)
  count : t.readReg64 .x5 = BitVec.ofNat 64 q.count
  data : t.readReg64 .x6 = proposal (s.readReg64 .x1) q
  slot : t.readReg64 .x12 = BitVec.ofNat 64 (q.entries.length-i)
  now : t.readReg64 .x14 = q.now
  ttl : t.readReg64 .x15 = q.ttl
  cursor : t.readReg64 .x3 = record (s.readReg64 .x0) q i
  pos : t.readReg64 .x9 = BitVec.ofNat 64 j

structure Advance (b : Word) (s : State) (q : Request) (t : State) (i : Nat) : Prop where
  pc : t.pc = b + 120#64
  live : t.status = .Running
  mem : t.mem = s.mem
  out : t.readReg64 .x2 = (s.readReg64 .x2)
  link : t.readReg64 .lr = (s.readReg64 .lr)
  count : t.readReg64 .x5 = BitVec.ofNat 64 q.count
  data : t.readReg64 .x6 = proposal (s.readReg64 .x1) q
  slot : t.readReg64 .x12 = BitVec.ofNat 64 (q.entries.length-i)
  now : t.readReg64 .x14 = q.now
  ttl : t.readReg64 .x15 = q.ttl
  cursor : t.readReg64 .x3 = record (s.readReg64 .x0) q i

structure Hit (b : Word) (s : State) (t : State) : Prop where
  pc : t.pc = b + 140#64
  live : t.status = .Running
  mem : t.mem = s.mem
  out : t.readReg64 .x2 = (s.readReg64 .x2)
  link : t.readReg64 .lr = (s.readReg64 .lr)

structure Found (b : Word) (s : State) (value : Word) (t : State) : Prop where
  pc : t.pc = b + 144#64
  live : t.status = .Running
  mem : t.mem = s.mem
  out : t.readReg64 .x2 = (s.readReg64 .x2)
  link : t.readReg64 .lr = (s.readReg64 .lr)
  valueAt : t.readReg64 .x7 = value

theorem empty {b : Word} {s t : State} {q : Request} {i : Nat}
    (entry : CallBoundary b s q) (inv : Invariant b s q t i)
    (last : i = q.entries.length) :
    let path := [11, 33, 34]
    Located b t path ∧ Found b s 0 (roll t path) ∧
    observePath t path = [(b+44,[]),(b+132,[]),(b+136,[])] := by
  subst i
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Found.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, compare_z, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.link, inv.cursor, inv.slot, inv.now, inv.ttl, inv.count, inv.data]

theorem startBytes {b : Word} {s t : State} {q : Request} {i : Nat}
    (entry : CallBoundary b s q) (inv : Invariant b s q t i)
    {e : Entry} (_inside : e ∈ q.entries) (bound : i < q.entries.length)
    (read : s.mem.read64 (record (s.readReg64 .x0) q i + 8) = BitVec.ofNat 64 e.length)
    (stamp : s.mem.read64 (record (s.readReg64 .x0) q i) = e.stamp)
    (length : e.length = q.count) (young : live q e) :
    let path := [11, 12, 13, 14, 15, 16, 17, 18, 19]
    Located b t path ∧ BytesAt b s q (roll t path) i 0 ∧
    observePath t path = [(b+44,[]),(b+48,[.read (record (s.readReg64 .x0) q i+8) 8]),(b+52,[]),(b+56,[]),(b+60,[.read (record (s.readReg64 .x0) q i) 8]),(b+64,[]),(b+68,[]),(b+72,[]),(b+76,[])] := by
  have h := entry.row i bound
  have left := h.1
  have right := h.2.1
  simp at read right
  have nz : BitVec.ofNat 64 (q.entries.length-i) ≠ 0#64 := by
    intro h
    have := (eq_word (i:=q.entries.length-i) (j:=0) (by have := slots entry.valid; omega) (by decide)).mp h
    omega
  unfold live at young
  have check : ¬(q.ttl.toNat ≤ (q.now - e.stamp).toNat) := by rw [BitVec.lt_def] at young; omega
  simp [-Nat.not_le] at check
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply BytesAt.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, compare_z, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.link, inv.cursor, inv.slot, inv.now, inv.ttl, inv.count, inv.data, read, left, right, stamp, nz, length, compare_carry, check]

theorem expired {b : Word} {s t : State} {q : Request} {i : Nat}
    (entry : CallBoundary b s q) (inv : Invariant b s q t i)
    {e : Entry} (_inside : e ∈ q.entries) (bound : i < q.entries.length)
    (read : s.mem.read64 (record (s.readReg64 .x0) q i + 8) = BitVec.ofNat 64 e.length)
    (stamp : s.mem.read64 (record (s.readReg64 .x0) q i) = e.stamp)
    (length : e.length = q.count) (young : ¬live q e) :
    let path := [11, 12, 13, 14, 15, 16, 17, 18]
    Located b t path ∧ Advance b s q (roll t path) i ∧
    observePath t path = [(b+44,[]),(b+48,[.read (record (s.readReg64 .x0) q i+8) 8]),(b+52,[]),(b+56,[]),(b+60,[.read (record (s.readReg64 .x0) q i) 8]),(b+64,[]),(b+68,[]),(b+72,[])] := by
  have h := entry.row i bound
  have left := h.1
  have right := h.2.1
  simp at read right
  have nz : BitVec.ofNat 64 (q.entries.length-i) ≠ 0#64 := by
    intro h
    have := (eq_word (i:=q.entries.length-i) (j:=0) (by have := slots entry.valid; omega) (by decide)).mp h
    omega
  unfold live at young
  have check : (q.ttl.toNat ≤ (q.now - e.stamp).toNat) := by rw [BitVec.lt_def] at young; omega
  simp [-Nat.not_le] at check
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Advance.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, compare_z, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.link, inv.cursor, inv.slot, inv.now, inv.ttl, inv.count, inv.data, read, left, right, stamp, nz, length, compare_carry, check]

theorem wrongLength {b : Word} {s t : State} {q : Request} {i : Nat}
    (entry : CallBoundary b s q) (inv : Invariant b s q t i)
    {e : Entry} (inside : e ∈ q.entries) (bound : i < q.entries.length)
    (read : s.mem.read64 (record (s.readReg64 .x0) q i + 8) = BitVec.ofNat 64 e.length)
    (_stamp : s.mem.read64 (record (s.readReg64 .x0) q i) = e.stamp)
    (length : e.length ≠ q.count) :
    let path := [11, 12, 13, 14]
    Located b t path ∧ Advance b s q (roll t path) i ∧
    observePath t path = [(b+44,[]),(b+48,[.read (record (s.readReg64 .x0) q i+8) 8]),(b+52,[]),(b+56,[])] := by
  have h := entry.row i bound
  have left := h.1
  have right := h.2.1
  simp at read right
  have nz : BitVec.ofNat 64 (q.entries.length-i) ≠ 0#64 := by
    intro h
    have := (eq_word (i:=q.entries.length-i) (j:=0) (by have := slots entry.valid; omega) (by decide)).mp h
    omega
  have diff : BitVec.ofNat 64 e.length ≠ BitVec.ofNat 64 q.count :=
    mt (eq_word (by have := length_bound entry.valid inside; omega)
      (by have := count_bound entry.valid; omega)).mp length
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Advance.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, compare_z, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.link, inv.cursor, inv.slot, inv.now, inv.ttl, inv.count, inv.data, read, left, right, nz, diff]

theorem allEqual {b : Word} {s t : State} {q : Request} {i j : Nat}
    (entry : CallBoundary b s q) (inv : BytesAt b s q t i j)
    (last : j = q.count) :
    let path := [20, 21]
    Located b t path ∧ Hit b s (roll t path) ∧
    observePath t path = [(b+80,[]),(b+84,[])] := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Hit.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, compare_z, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.link, inv.cursor, inv.slot, inv.now, inv.ttl, inv.count, inv.data, inv.pos, last]

theorem success {b : Word} {s t : State} {q : Request} (entry : CallBoundary b s q) (inv : Hit b s t) :
    Located b t [35] ∧ Found b s 1 (roll t [35]) ∧
    observePath t [35] = [(b+140,[])] := by
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Found.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, compare_z, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.link]

theorem equalByte {b : Word} {s t : State} {q : Request} {i j : Nat}
    (entry : CallBoundary b s q) (inv : BytesAt b s q t i j)
    {x y : BitVec 8} (inside : i < q.entries.length) (bound : j < q.count) (small : j < 32)
    (left : s.mem.read8 ((proposal (s.readReg64 .x1) q) + BitVec.ofNat 64 j) = x)
    (right : s.mem.read8 ((record (s.readReg64 .x0) q i) + 16#64 + BitVec.ofNat 64 j) = y)
    (matchByte : x = y) :
    let path := [20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
    let p := (record (s.readReg64 .x0) q i)
    let l := (proposal (s.readReg64 .x1) q) + BitVec.ofNat 64 j
    let r := p + 16#64 + BitVec.ofNat 64 j
    Located b t path ∧ BytesAt b s q (roll t path) i (j+1) ∧
    observePath t path = [(b+80,[]),(b+84,[]),(b+88,[]),(b+92,[]),(b+96,[.read (l) 1]),(b+100,[.read (r) 1]),(b+104,[]),(b+108,[]),(b+112,[]),(b+116,[])] := by
  have ne : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 q.count :=
    mt (eq_word (by have := count_bound entry.valid; omega)
      (by have := count_bound entry.valid; omega)).mp (by omega)
  have leftOk := entry.input j bound
  have rightOk := (entry.row i inside).2.2 j small
  simp at rightOk
  rw [BitVec.add_assoc, BitVec.add_comm (16#64)] at rightOk
  rw [BitVec.add_assoc, BitVec.add_comm (16#64)] at right
  have sameByte : x.setWidth 64 = y.setWidth 64 := by
    rw [matchByte]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply BytesAt.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, compare_z, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.link, inv.cursor, inv.slot, inv.now, inv.ttl, inv.count, inv.data, inv.pos, ne, left, right, leftOk, rightOk, sameByte, BitVec.ofNat_add, BitVec.add_comm (16#64) (BitVec.ofNat 64 j)]

theorem differentByte {b : Word} {s t : State} {q : Request} {i j : Nat}
    (entry : CallBoundary b s q) (inv : BytesAt b s q t i j)
    {x y : BitVec 8} (inside : i < q.entries.length) (bound : j < q.count) (small : j < 32)
    (left : s.mem.read8 ((proposal (s.readReg64 .x1) q) + BitVec.ofNat 64 j) = x)
    (right : s.mem.read8 ((record (s.readReg64 .x0) q i) + 16#64 + BitVec.ofNat 64 j) = y)
    (matchByte : x ≠ y) :
    let path := [20, 21, 22, 23, 24, 25, 26, 27]
    let p := (record (s.readReg64 .x0) q i)
    let l := (proposal (s.readReg64 .x1) q) + BitVec.ofNat 64 j
    let r := p + 16#64 + BitVec.ofNat 64 j
    Located b t path ∧ Advance b s q (roll t path) i ∧
    observePath t path = [(b+80,[]),(b+84,[]),(b+88,[]),(b+92,[]),(b+96,[.read (l) 1]),(b+100,[.read (r) 1]),(b+104,[]),(b+108,[])] := by
  have ne : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 q.count :=
    mt (eq_word (by have := count_bound entry.valid; omega)
      (by have := count_bound entry.valid; omega)).mp (by omega)
  have leftOk := entry.input j bound
  have rightOk := (entry.row i inside).2.2 j small
  simp at rightOk
  rw [BitVec.add_assoc, BitVec.add_comm (16#64)] at rightOk
  rw [BitVec.add_assoc, BitVec.add_comm (16#64)] at right
  have sameByte : x.setWidth 64 ≠ y.setWidth 64 := by
    intro h; exact matchByte (BitVec.eq_of_toNat_eq (by have a := congrArg BitVec.toNat h; simp only [BitVec.toNat_setWidth] at a; omega))
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Advance.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, compare_z, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.link, inv.cursor, inv.slot, inv.now, inv.ttl, inv.count, inv.data, inv.pos, ne, left, right, leftOk, rightOk, sameByte, BitVec.ofNat_add, BitVec.add_comm (16#64) (BitVec.ofNat 64 j)]

theorem advance {b : Word} {s t : State} {q : Request} {i : Nat}
    (entry : CallBoundary b s q) (inv : Advance b s q t i) (inside : i < q.entries.length) :
    let path := [30, 31, 32]
    Located b t path ∧ Invariant b s q (roll t path) (i+1) ∧
    observePath t path = [(b+120,[]),(b+124,[]),(b+128,[])] := by
  have step : BitVec.ofNat 64 (q.entries.length-i) - 1#64 =
      BitVec.ofNat 64 (q.entries.length-(i+1)) := by
    rw [show q.entries.length-i = q.entries.length-(i+1)+1 by omega,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Invariant.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, compare_z, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.link, inv.cursor, inv.slot, inv.now, inv.ttl, inv.count, inv.data, step, record_step]

end Libp2p.Dontwant.ARM64
