import Proofs.ShellAddressARM64Steps
import Proofs.TopicGetScanARM64Frame
import Proofs.TopicFindReference
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.OnTopicParamsSearch.ARM64
open Libp2p.TopicGet.Scan.ARM64 hiding Word
open Arm64
open Libp2p.TopicFind
open Libp2p.TopicFind.ARM64 (stepEffect load write)
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry write8_allPerm write64_outside)
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 6000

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
  comparePath [16, 17] (fun _ _ => [18, 19, 20, 21, 22, 23]) [24, 25] 0 0 xs ys

def loopSites (q : Request) (rows : List Entry) : List Nat :=
  scan (name q) 0 [7, 8, 29] (fun _ => [7, 8, 9, 10, 11, 12, 13, 14]) [15] [16, 17]
    (fun _ _ => [18, 19, 20, 21, 22, 23]) [24, 25] [26, 27, 28] 0 (rows.map Entry.name)

structure Invariant (b : Word) (s : State) (q : Request) (t : State) (i : Nat) : Prop where
  pc : t.pc = b + 28#64
  live : t.status = .Running
  mem : t.mem = s.mem
  out : t.readReg64 .x2 = (s.readReg64 .x2)
  src : t.readReg64 .x1 = s.readReg64 .x1
  link : t.readReg64 .lr = (s.readReg64 .lr)
  cursor : t.readReg64 .x3 = (record (s.readReg64 .x0) q i)
  limit : t.readReg64 .x4 = BitVec.ofNat 64 q.entries.length
  count : t.readReg64 .x5 = BitVec.ofNat 64 q.count
  data : t.readReg64 .x6 = (proposal (s.readReg64 .x1) q)
  index : t.readReg64 .x7 = BitVec.ofNat 64 i

structure BytesAt (b : Word) (s : State) (q : Request) (t : State) (i j : Nat) : Prop where
  pc : t.pc = b + 64#64
  live : t.status = .Running
  mem : t.mem = s.mem
  out : t.readReg64 .x2 = (s.readReg64 .x2)
  src : t.readReg64 .x1 = s.readReg64 .x1
  link : t.readReg64 .lr = (s.readReg64 .lr)
  cursor : t.readReg64 .x3 = (record (s.readReg64 .x0) q i)
  limit : t.readReg64 .x4 = BitVec.ofNat 64 q.entries.length
  count : t.readReg64 .x5 = BitVec.ofNat 64 q.count
  data : t.readReg64 .x6 = (proposal (s.readReg64 .x1) q)
  index : t.readReg64 .x7 = BitVec.ofNat 64 i
  pos : t.readReg64 .x9 = BitVec.ofNat 64 j

structure Advance (b : Word) (s : State) (q : Request) (t : State) (i : Nat) : Prop where
  pc : t.pc = b + 104#64
  live : t.status = .Running
  mem : t.mem = s.mem
  out : t.readReg64 .x2 = (s.readReg64 .x2)
  src : t.readReg64 .x1 = s.readReg64 .x1
  link : t.readReg64 .lr = (s.readReg64 .lr)
  cursor : t.readReg64 .x3 = (record (s.readReg64 .x0) q i)
  limit : t.readReg64 .x4 = BitVec.ofNat 64 q.entries.length
  count : t.readReg64 .x5 = BitVec.ofNat 64 q.count
  data : t.readReg64 .x6 = (proposal (s.readReg64 .x1) q)
  index : t.readReg64 .x7 = BitVec.ofNat 64 i

structure Found (b : Word) (s : State) (q : Request) (value : Word) (t : State) : Prop where
  pc : t.pc = b + 120#64
  live : t.status = .Running
  mem : t.mem = s.mem
  out : t.readReg64 .x2 = (s.readReg64 .x2)
  src : t.readReg64 .x1 = s.readReg64 .x1
  link : t.readReg64 .lr = (s.readReg64 .lr)
  valueAt : t.readReg64 .x7 = value
  absent : value = sentinel →
    t.readReg64 .x3 = record (s.readReg64 .x0) q q.entries.length ∧
    t.readReg64 .x4 = BitVec.ofNat 64 q.entries.length
  present : value ≠ sentinel → value.toNat < q.entries.length ∧
    t.readReg64 .x3 = record (s.readReg64 .x0) q value.toNat

theorem empty {b : Word} {s t : State} {q : Request} {i : Nat}
    (entry : CallBoundary b s q) (inv : Invariant b s q t i)
    (last : i = q.entries.length) :
    let path := [7, 8, 29]
    let _p := (record (s.readReg64 .x0) q i)
    Located b t path ∧ Found b s q sentinel (roll t path) ∧
    observePath t path = [(b+28,[]),(b+32,[]),(b+116,[])] := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Found.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions,TopicFind.ARM64.instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, compare_z, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.src, inv.link, inv.cursor, inv.limit, inv.count, inv.data, inv.index, last]

theorem startBytes {b : Word} {s t : State} {q : Request} {i : Nat}
    (entry : CallBoundary b s q) (inv : Invariant b s q t i)
    {e : Entry} (inside : e ∈ q.entries) (bound : i < q.entries.length)
    (read : s.mem.read64 (record (s.readReg64 .x0) q i + 16#64) = BitVec.ofNat 64 e.raw)
    (used : s.mem.read64 (record (s.readReg64 .x0) q i) = (if e.used then 1#64 else 0#64)) (length : e.length = q.count) :
    let path := [7, 8, 9, 10, 11, 12, 13, 14, 15]
    let p := (record (s.readReg64 .x0) q i)
    Located b t path ∧ BytesAt b s q (roll t path) i 0 ∧
    observePath t path = [(b+28,[]),(b+32,[]),(b+36,[.read (p+16) 8]),(b+40,[.read p 8]),(b+44,[]),(b+48,[]),(b+52,[]),(b+56,[]),(b+60,[])] := by
  have ne : BitVec.ofNat 64 i ≠ BitVec.ofNat 64 q.entries.length :=
    mt (eq_word (by have := entry.valid.limit; omega) (by have := entry.valid.limit; omega)).mp (by omega)
  have eq : BitVec.ofNat 64 e.length = BitVec.ofNat 64 q.count := by
    simp only [ne_eq, eq_word (i := e.length) (j := q.count) (by have := length_bound entry.valid inside; omega) (by have := count_bound entry.valid; omega)]
    exact length
  have can := (entry.row i bound).1
  have flag := (entry.row i bound).2.1
  simp at can
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply BytesAt.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions,TopicFind.ARM64.instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, compare_z, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.src, inv.link, inv.cursor, inv.limit, inv.count, inv.data, inv.index, ne, read, used, width_eq, eq, can, flag]

theorem wrongLength {b : Word} {s t : State} {q : Request} {i : Nat}
    (entry : CallBoundary b s q) (inv : Invariant b s q t i)
    {e : Entry} (inside : e ∈ q.entries) (bound : i < q.entries.length)
    (read : s.mem.read64 (record (s.readReg64 .x0) q i + 16#64) = BitVec.ofNat 64 e.raw)
    (used : s.mem.read64 (record (s.readReg64 .x0) q i) = (if e.used then 1#64 else 0#64)) (length : e.length ≠ q.count) :
    let path := [7, 8, 9, 10, 11, 12, 13, 14]
    let p := (record (s.readReg64 .x0) q i)
    Located b t path ∧ Advance b s q (roll t path) i ∧
    observePath t path = [(b+28,[]),(b+32,[]),(b+36,[.read (p+16) 8]),(b+40,[.read p 8]),(b+44,[]),(b+48,[]),(b+52,[]),(b+56,[])] := by
  have ne : BitVec.ofNat 64 i ≠ BitVec.ofNat 64 q.entries.length :=
    mt (eq_word (by have := entry.valid.limit; omega) (by have := entry.valid.limit; omega)).mp (by omega)
  have eq : BitVec.ofNat 64 e.length ≠ BitVec.ofNat 64 q.count := by
    simp only [ne_eq, eq_word (i := e.length) (j := q.count) (by have := length_bound entry.valid inside; omega) (by have := count_bound entry.valid; omega)]
    exact length
  have can := (entry.row i bound).1
  have flag := (entry.row i bound).2.1
  simp at can
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Advance.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions,TopicFind.ARM64.instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, compare_z, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.src, inv.link, inv.cursor, inv.limit, inv.count, inv.data, inv.index, ne, read, used, width_eq, eq, can, flag]

theorem allEqual {b : Word} {s t : State} {q : Request} {i j : Nat}
    (entry : CallBoundary b s q) (inv : BytesAt b s q t i j)
    (inside : i < q.entries.length) (last : j = q.count) :
    let path := [16, 17]
    let _p := (record (s.readReg64 .x0) q i)
    Located b t path ∧ Found b s q (BitVec.ofNat 64 i) (roll t path) ∧
    observePath t path = [(b+64,[]),(b+68,[])] := by
  have size : i < 2^64 := by have := entry.valid.limit; omega
  have notMiss : BitVec.ofNat 64 i ≠ sentinel := by
    intro h
    have small := entry.valid.limit
    have eq := congrArg BitVec.toNat h
    simp [sentinel,Nat.mod_eq_of_lt (show i < 2^64 by omega)] at eq
    omega
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Found.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions,TopicFind.ARM64.instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, compare_z, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.src, inv.link, inv.cursor, inv.limit, inv.count, inv.data, inv.index, inv.pos, notMiss, last,inside,Nat.mod_eq_of_lt size]

theorem equalByte {b : Word} {s t : State} {q : Request} {i j : Nat}
    (entry : CallBoundary b s q) (inv : BytesAt b s q t i j)
    {x y : BitVec 8} (inside : i < q.entries.length) (bound : j < q.count) (small : j < 264)
    (left : s.mem.read8 ((proposal (s.readReg64 .x1) q) + BitVec.ofNat 64 j) = x)
    (right : s.mem.read8 ((record (s.readReg64 .x0) q i) + 24#64 + BitVec.ofNat 64 j) = y)
    (matchByte : x = y) :
    let path := [16, 17, 18, 19, 20, 21, 22, 23, 24, 25]
    let p := (record (s.readReg64 .x0) q i)
    let l := (proposal (s.readReg64 .x1) q) + BitVec.ofNat 64 j
    let r := p + 24#64 + BitVec.ofNat 64 j
    Located b t path ∧ BytesAt b s q (roll t path) i (j+1) ∧
    observePath t path = [(b+64,[]),(b+68,[]),(b+72,[]),(b+76,[]),(b+80,[.read l 1]),(b+84,[.read r 1]),(b+88,[]),
     (b+92,[]),(b+96,[]),(b+100,[])] := by
  have ne : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 q.count :=
    mt (eq_word (by have := count_bound entry.valid; omega)
      (by have := count_bound entry.valid; omega)).mp (by omega)
  have leftOk := entry.input j bound
  have rightOk := (entry.row i inside).2.2 j small
  simp at rightOk
  rw [BitVec.add_assoc, BitVec.add_comm (24#64)] at rightOk
  rw [BitVec.add_assoc, BitVec.add_comm (24#64)] at right
  have sameByte : x.setWidth 64 = y.setWidth 64 := by
    rw [matchByte]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply BytesAt.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions,TopicFind.ARM64.instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, compare_z, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.src, inv.link, inv.cursor, inv.limit, inv.count, inv.data, inv.index, inv.pos, ne, left, right, leftOk, rightOk, sameByte, BitVec.ofNat_add, BitVec.add_comm (24#64) (BitVec.ofNat 64 j)]

theorem differentByte {b : Word} {s t : State} {q : Request} {i j : Nat}
    (entry : CallBoundary b s q) (inv : BytesAt b s q t i j)
    {x y : BitVec 8} (inside : i < q.entries.length) (bound : j < q.count) (small : j < 264)
    (left : s.mem.read8 ((proposal (s.readReg64 .x1) q) + BitVec.ofNat 64 j) = x)
    (right : s.mem.read8 ((record (s.readReg64 .x0) q i) + 24#64 + BitVec.ofNat 64 j) = y)
    (matchByte : x ≠ y) :
    let path := [16, 17, 18, 19, 20, 21, 22, 23]
    let p := (record (s.readReg64 .x0) q i)
    let l := (proposal (s.readReg64 .x1) q) + BitVec.ofNat 64 j
    let r := p + 24#64 + BitVec.ofNat 64 j
    Located b t path ∧ Advance b s q (roll t path) i ∧
    observePath t path = [(b+64,[]),(b+68,[]),(b+72,[]),(b+76,[]),(b+80,[.read l 1]),(b+84,[.read r 1]),(b+88,[]),
     (b+92,[])] := by
  have ne : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 q.count :=
    mt (eq_word (by have := count_bound entry.valid; omega)
      (by have := count_bound entry.valid; omega)).mp (by omega)
  have leftOk := entry.input j bound
  have rightOk := (entry.row i inside).2.2 j small
  simp at rightOk
  rw [BitVec.add_assoc, BitVec.add_comm (24#64)] at rightOk
  rw [BitVec.add_assoc, BitVec.add_comm (24#64)] at right
  have sameByte : x.setWidth 64 ≠ y.setWidth 64 := by
    intro h; exact matchByte (BitVec.eq_of_toNat_eq (by have a := congrArg BitVec.toNat h; simp only [BitVec.toNat_setWidth] at a; omega))
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Advance.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions,TopicFind.ARM64.instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, compare_z, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.src, inv.link, inv.cursor, inv.limit, inv.count, inv.data, inv.index, inv.pos, ne, left, right, leftOk, rightOk, sameByte, BitVec.ofNat_add, BitVec.add_comm (24#64) (BitVec.ofNat 64 j)]

theorem advance {b : Word} {s t : State} {q : Request} {i : Nat}
    (entry : CallBoundary b s q) (inv : Advance b s q t i) :
    let path := [26, 27, 28]
    let _p := (record (s.readReg64 .x0) q i)
    Located b t path ∧ Invariant b s q (roll t path) (i+1) ∧
    observePath t path = [(b+104,[]),(b+108,[]),(b+112,[])] := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Invariant.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions,TopicFind.ARM64.instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, compare_z, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.src, inv.link, inv.cursor, inv.limit, inv.count, inv.data, inv.index, record_next, BitVec.ofNat_add]

end Libp2p.OnTopicParamsSearch.ARM64
