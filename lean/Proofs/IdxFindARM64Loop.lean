import Proofs.ShellAddressARM64Steps
import Proofs.IdxFindARM64Frame
import Proofs.IdxFindReference
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.IdxFind.ARM64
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
  comparePath [18, 19] (fun _ _ => [20, 21, 22, 23, 24, 25]) [26, 27] 0 0 xs ys

def loopSites (q : Request) (rows : List Entry) : List Nat :=
  scan (name q) 0 [9, 10, 11, 32] (fun _ => [9, 10, 11, 12, 13, 14, 15, 16]) [17] [18, 19]
    (fun _ _ => [20, 21, 22, 23, 24, 25]) [26, 27] [28, 29, 30, 31] (fun _ => 0) 0 (rows.map Entry.name)

structure Invariant (b : Word) (s : State) (q : Request) (t : State) (i : Nat) : Prop where
  pc : t.pc = b + 36#64
  live : t.status = .Running
  mem : t.mem = s.mem
  out : t.readReg64 .x2 = (s.readReg64 .x2)
  link : t.readReg64 .lr = (s.readReg64 .lr)
  idx : t.readReg64 .x4 = s.readReg64 .x0 + BitVec.ofNat 64 q.index
  count : t.readReg64 .x5 = BitVec.ofNat 64 q.count
  data : t.readReg64 .x6 = proposal (s.readReg64 .x1) q
  slot : t.readReg64 .x12 = BitVec.ofNat 64 (pos q i)
  stride : t.readReg64 .x13 = BitVec.ofNat 64 q.stride
  table : t.readReg64 .x14 = s.readReg64 .x0 + BitVec.ofNat 64 q.table
  limit : t.readReg64 .x15 = BitVec.ofNat 64 q.slots

structure BytesAt (b : Word) (s : State) (q : Request) (t : State) (i j : Nat) : Prop where
  pc : t.pc = b + 72#64
  live : t.status = .Running
  mem : t.mem = s.mem
  out : t.readReg64 .x2 = (s.readReg64 .x2)
  link : t.readReg64 .lr = (s.readReg64 .lr)
  idx : t.readReg64 .x4 = s.readReg64 .x0 + BitVec.ofNat 64 q.index
  count : t.readReg64 .x5 = BitVec.ofNat 64 q.count
  data : t.readReg64 .x6 = proposal (s.readReg64 .x1) q
  slot : t.readReg64 .x12 = BitVec.ofNat 64 (pos q i)
  stride : t.readReg64 .x13 = BitVec.ofNat 64 q.stride
  table : t.readReg64 .x14 = s.readReg64 .x0 + BitVec.ofNat 64 q.table
  limit : t.readReg64 .x15 = BitVec.ofNat 64 q.slots
  cursor : t.readReg64 .x3 = record (s.readReg64 .x0) q i
  index : t.readReg64 .x7 = BitVec.ofNat 64 (row q i)
  pos : t.readReg64 .x9 = BitVec.ofNat 64 j

structure Advance (b : Word) (s : State) (q : Request) (t : State) (i : Nat) : Prop where
  pc : t.pc = b + 112#64
  live : t.status = .Running
  mem : t.mem = s.mem
  out : t.readReg64 .x2 = (s.readReg64 .x2)
  link : t.readReg64 .lr = (s.readReg64 .lr)
  idx : t.readReg64 .x4 = s.readReg64 .x0 + BitVec.ofNat 64 q.index
  count : t.readReg64 .x5 = BitVec.ofNat 64 q.count
  data : t.readReg64 .x6 = proposal (s.readReg64 .x1) q
  slot : t.readReg64 .x12 = BitVec.ofNat 64 (pos q i)
  stride : t.readReg64 .x13 = BitVec.ofNat 64 q.stride
  table : t.readReg64 .x14 = s.readReg64 .x0 + BitVec.ofNat 64 q.table
  limit : t.readReg64 .x15 = BitVec.ofNat 64 q.slots

structure Found (b : Word) (s : State) (value : Word) (t : State) : Prop where
  pc : t.pc = b + 132#64
  live : t.status = .Running
  mem : t.mem = s.mem
  out : t.readReg64 .x2 = (s.readReg64 .x2)
  link : t.readReg64 .lr = (s.readReg64 .lr)
  valueAt : t.readReg64 .x7 = value

private theorem cell_addr (state : Word) (q : Request) (i : Nat) :
    state + (BitVec.ofNat 64 q.index + (BitVec.ofNat 64 (pos q i) <<< (2 : Nat))) =
    cell state q i := by
  rw [cell,BitVec.shiftLeft_eq_mul_twoPow,BitVec.ofNat_add,BitVec.ofNat_mul]
  rfl

private theorem row_addr (state : Word) (q : Request) (i : Nat) (e : Entry)
    (atRow : row q i = e.index) :
    state + (BitVec.ofNat 64 q.table + BitVec.ofNat 64 e.index * BitVec.ofNat 64 q.stride) =
      record state q i := by
  rw [record,atRow,BitVec.ofNat_add,BitVec.ofNat_mul]

theorem empty {b : Word} {s t : State} {q : Request} {i : Nat}
    (entry : CallBoundary b s q) (inv : Invariant b s q t i)
    (last : i = q.entries.length)
    (vacant : s.mem.read32 (cell (s.readReg64 .x0) q i) = 0) :
    let path := [9, 10, 11, 32]
    Located b t path ∧ Found b s sentinel (roll t path) ∧
    observePath t path = [(b+36,[]),(b+40,[.read (cell (s.readReg64 .x0) q q.entries.length) 4]),(b+44,[]),(b+128,[])] := by
  subst i
  have grant := entry.slot q.entries.length
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Found.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, compare_z, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.link, inv.idx, inv.limit, inv.count, inv.data, inv.slot, inv.stride, inv.table, cell_addr, grant, vacant]

theorem startBytes {b : Word} {s t : State} {q : Request} {i : Nat}
    (entry : CallBoundary b s q) (inv : Invariant b s q t i)
    {e : Entry} (inside : e ∈ q.entries) (bound : i < q.entries.length)
    (atRow : row q i = e.index)
    (used : s.mem.read32 (cell (s.readReg64 .x0) q i) = BitVec.ofNat 32 (e.index+1))
    (read : s.mem.read64 (record (s.readReg64 .x0) q i) = BitVec.ofNat 64 e.length)
    (length : e.length = q.count) :
    let path := [9, 10, 11, 12, 13, 14, 15, 16, 17]
    let state := s.readReg64 .x0
    Located b t path ∧ BytesAt b s q (roll t path) i 0 ∧
    observePath t path = [(b+36,[]), (b+40,[.read (cell state q i) 4]), (b+44,[]), (b+48,[]), (b+52,[]), (b+56,[.read (record state q i) 8]), (b+60,[]), (b+64,[]), (b+68,[])] := by
  have eq : BitVec.ofNat 64 e.length = BitVec.ofNat 64 q.count := by
    simp only [ne_eq, eq_word (i := e.length) (j := q.count) (by have := length_bound entry.valid inside; omega) (by have := count_bound entry.valid; omega)]
    exact length
  have can := (entry.row i bound).1
  have grant := entry.slot i
  obtain ⟨wide,nz⟩ := cell_word (entry_small entry.valid inside)
  simp at nz
  have address := row_addr (s.readReg64 .x0) q i e atRow
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply BytesAt.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, compare_z, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.link, inv.idx, inv.limit, inv.count, inv.data, inv.slot, inv.stride, inv.table,
      cell_addr, grant, used, wide, nz, BitVec.add_sub_cancel, address, can, read, eq, atRow]

theorem wrongLength {b : Word} {s t : State} {q : Request} {i : Nat}
    (entry : CallBoundary b s q) (inv : Invariant b s q t i)
    {e : Entry} (inside : e ∈ q.entries) (bound : i < q.entries.length)
    (atRow : row q i = e.index)
    (used : s.mem.read32 (cell (s.readReg64 .x0) q i) = BitVec.ofNat 32 (e.index+1))
    (read : s.mem.read64 (record (s.readReg64 .x0) q i) = BitVec.ofNat 64 e.length)
    (length : e.length ≠ q.count) :
    let path := [9, 10, 11, 12, 13, 14, 15, 16]
    let state := s.readReg64 .x0
    Located b t path ∧ Advance b s q (roll t path) i ∧
    observePath t path = [(b+36,[]), (b+40,[.read (cell state q i) 4]), (b+44,[]), (b+48,[]), (b+52,[]), (b+56,[.read (record state q i) 8]), (b+60,[]), (b+64,[])] := by
  have eq : BitVec.ofNat 64 e.length ≠ BitVec.ofNat 64 q.count := by
    simp only [ne_eq, eq_word (i := e.length) (j := q.count) (by have := length_bound entry.valid inside; omega) (by have := count_bound entry.valid; omega)]
    exact length
  have can := (entry.row i bound).1
  have grant := entry.slot i
  obtain ⟨wide,nz⟩ := cell_word (entry_small entry.valid inside)
  simp at nz
  have address := row_addr (s.readReg64 .x0) q i e atRow
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Advance.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, compare_z, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.link, inv.idx, inv.limit, inv.count, inv.data, inv.slot, inv.stride, inv.table,
      cell_addr, grant, used, wide, nz, BitVec.add_sub_cancel, address, can, read, eq, atRow]

theorem allEqual {b : Word} {s t : State} {q : Request} {i j : Nat}
    (entry : CallBoundary b s q) (inv : BytesAt b s q t i j)
    (last : j = q.count) :
    let path := [18, 19]
    let _p := (record (s.readReg64 .x0) q i)
    Located b t path ∧ Found b s (BitVec.ofNat 64 (row q i)) (roll t path) ∧
    observePath t path = [(b+72,[]),(b+76,[])] := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Found.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, compare_z, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.link, inv.cursor, inv.idx, inv.slot, inv.stride, inv.table, inv.limit, inv.count, inv.data, inv.index, inv.pos, last]

theorem equalByte {b : Word} {s t : State} {q : Request} {i j : Nat}
    (entry : CallBoundary b s q) (inv : BytesAt b s q t i j)
    {x y : BitVec 8} (inside : i < q.entries.length) (bound : j < q.count) (small : j < 32)
    (left : s.mem.read8 ((proposal (s.readReg64 .x1) q) + BitVec.ofNat 64 j) = x)
    (right : s.mem.read8 ((record (s.readReg64 .x0) q i) + 8#64 + BitVec.ofNat 64 j) = y)
    (matchByte : x = y) :
    let path := [18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
    let p := (record (s.readReg64 .x0) q i)
    let l := (proposal (s.readReg64 .x1) q) + BitVec.ofNat 64 j
    let r := p + 8#64 + BitVec.ofNat 64 j
    Located b t path ∧ BytesAt b s q (roll t path) i (j+1) ∧
    observePath t path = [(b+72,[]),(b+76,[]),(b+80,[]),(b+84,[]),(b+88,[.read l 1]),(b+92,[.read r 1]),(b+96,[]),
     (b+100,[]),(b+104,[]),(b+108,[])] := by
  have ne : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 q.count :=
    mt (eq_word (by have := count_bound entry.valid; omega)
      (by have := count_bound entry.valid; omega)).mp (by omega)
  have leftOk := entry.input j bound
  have rightOk := (entry.row i inside).2 j small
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
      inv.pc, inv.live, inv.mem, inv.out, inv.link, inv.cursor, inv.idx, inv.slot, inv.stride, inv.table, inv.limit, inv.count, inv.data, inv.index, inv.pos, ne, left, right, leftOk, rightOk, sameByte, BitVec.ofNat_add, BitVec.add_comm (8#64) (BitVec.ofNat 64 j)]

theorem differentByte {b : Word} {s t : State} {q : Request} {i j : Nat}
    (entry : CallBoundary b s q) (inv : BytesAt b s q t i j)
    {x y : BitVec 8} (inside : i < q.entries.length) (bound : j < q.count) (small : j < 32)
    (left : s.mem.read8 ((proposal (s.readReg64 .x1) q) + BitVec.ofNat 64 j) = x)
    (right : s.mem.read8 ((record (s.readReg64 .x0) q i) + 8#64 + BitVec.ofNat 64 j) = y)
    (matchByte : x ≠ y) :
    let path := [18, 19, 20, 21, 22, 23, 24, 25]
    let p := (record (s.readReg64 .x0) q i)
    let l := (proposal (s.readReg64 .x1) q) + BitVec.ofNat 64 j
    let r := p + 8#64 + BitVec.ofNat 64 j
    Located b t path ∧ Advance b s q (roll t path) i ∧
    observePath t path = [(b+72,[]),(b+76,[]),(b+80,[]),(b+84,[]),(b+88,[.read l 1]),(b+92,[.read r 1]),(b+96,[]),
     (b+100,[])] := by
  have ne : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 q.count :=
    mt (eq_word (by have := count_bound entry.valid; omega)
      (by have := count_bound entry.valid; omega)).mp (by omega)
  have leftOk := entry.input j bound
  have rightOk := (entry.row i inside).2 j small
  simp at rightOk
  rw [BitVec.add_assoc, BitVec.add_comm (8#64)] at rightOk
  rw [BitVec.add_assoc, BitVec.add_comm (8#64)] at right
  have sameByte : x.setWidth 64 ≠ y.setWidth 64 := by
    intro h; exact matchByte (BitVec.eq_of_toNat_eq (by have a := congrArg BitVec.toNat h; simp only [BitVec.toNat_setWidth] at a; omega))
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Advance.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, compare_z, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.link, inv.cursor, inv.idx, inv.slot, inv.stride, inv.table, inv.limit, inv.count, inv.data, inv.index, inv.pos, ne, left, right, leftOk, rightOk, sameByte, BitVec.ofNat_add, BitVec.add_comm (8#64) (BitVec.ofNat 64 j)]

theorem advance {b : Word} {s t : State} {q : Request} {i : Nat}
    (entry : CallBoundary b s q) (inv : Advance b s q t i) :
    let path := [28, 29, 30, 31]
    Located b t path ∧ Invariant b s q (roll t path) (i+1) ∧
    observePath t path = [(b+112,[]),(b+116,[]),(b+120,[]),(b+124,[])] := by
  have step : (if BitVec.ofNat 64 (pos q i) + 1 = BitVec.ofNat 64 q.slots then (0 : Word)
      else BitVec.ofNat 64 (pos q i) + 1) = BitVec.ofNat 64 (pos q (i+1)) := by
    have lt := position_bound entry.valid i
    have lim := entry.valid.slots
    rw [step_pos entry.valid]
    have eq : (BitVec.ofNat 64 (pos q i) + 1 = BitVec.ofNat 64 q.slots) ↔ pos q i + 1 = q.slots := by
      change BitVec.ofNat 64 (pos q i) + BitVec.ofNat 64 1 = _ ↔ _
      rw [←BitVec.ofNat_add, ←BitVec.toNat_inj]
      simp only [BitVec.toNat_ofNat]
      omega
    simp only [eq]
    split <;> simp [BitVec.ofNat_add]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Invariant.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, compare_z, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.link, inv.idx, inv.limit, inv.count, inv.data, inv.slot, inv.stride, inv.table]
  exact step

end Libp2p.IdxFind.ARM64
