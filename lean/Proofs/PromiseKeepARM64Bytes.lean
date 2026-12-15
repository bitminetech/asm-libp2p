import Proofs.PromiseKeepARM64Memory
import Requirements.PromiseKeepARM64Equal

namespace Libp2p.PromiseKeep.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags)
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
set_option linter.unusedSimpArgs false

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

def byteSites (i n : Nat) : List Nat :=
  compareBytes [13, 14]
    (fun _ => [13, 14, 15, 16, 17, 18, 19, 20, 21, 22]) i n

def finishSites (hit : Bool) : List Nat :=
  [23, 24] ++ (if hit then [25] else []) ++ [26, 27, 28]

def visitSites (count : Nat) : Tag → List Nat
  | .vacant => [3, 4, 5, 6, 7] ++ [26, 27, 28]
  | .other => [3, 4, 5, 6, 7] ++ [8, 9, 10] ++ [26, 27, 28]
  | .checked hit => [3, 4, 5, 6, 7] ++ [8, 9, 10] ++ [11, 12] ++
      byteSites 0 count ++ finishSites hit

def loopSites (row : Word) (count : Nat) (tags : List Tag) : List Nat :=
  scan [3, 4, 29, 30] (fun _ => visitSites count) row tags

structure Invariant (b : Word) (s t : State) (p : Word) (n : Nat) (q : Request) (m : Memory) (pos : Word) : Prop where
  pc : t.pc = b + pos
  live : t.status = .Running
  input : t.readReg64 .x0 = (s.readReg64 .x0)
  output : t.readReg64 .x1 = p
  link : t.readReg64 .lr = s.readReg64 .lr
  count : t.readReg64 .x3 = BitVec.ofNat 64 n
  none : t.readReg64 .x4 = free
  same : t.mem = m
  len : t.readReg64 .x2 = size q

structure BytesAt (b : Word) (s t : State) (p : Word) (n : Nat) (q : Request) (m : Memory) (e : Entry) (i : Nat) (pos : Word) : Prop where
  pc : t.pc = b + pos
  live : t.status = .Running
  input : t.readReg64 .x0 = (s.readReg64 .x0)
  output : t.readReg64 .x1 = p
  link : t.readReg64 .lr = s.readReg64 .lr
  count : t.readReg64 .x3 = BitVec.ofNat 64 n
  none : t.readReg64 .x4 = free
  same : t.mem = m
  len : t.readReg64 .x2 = size q
  cursor : t.readReg64 .x6 = BitVec.ofNat 64 i
  acc : t.readReg64 .x7 = delta q e i

theorem oneByte {b : Word} {s t : State} {q : Request} {m : Memory} {p : Word} {n : Nat} {e : Entry} {idx i : Nat}
    (entry : CallBoundary b s q) (r : Ready b s q m) (u : Unseen s m idx)
    (atRow : p = record (s.readReg64 .x1) idx) (lt : idx < capacity)
    (inv : BytesAt b s t p n q m e i 52) (hi : i < q.count)
    (data : s.mem.read8 (p + BitVec.ofNat 64 i + 24) = e.data i) :
    let path := [13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
    Located b t path ∧ observePath t path = [((b + 52), []), ((b + 56), []), ((b + 60), []), ((b + 64), []), ((b + 68), [.read ((s.readReg64 .x0) + BitVec.ofNat 64 i + 8) 1]), ((b + 72), [.read (p + BitVec.ofNat 64 i + 24) 1]), ((b + 76), []), ((b + 80), []), ((b + 84), []), ((b + 88), [])] ∧
    BytesAt b s (roll t path) p n q m e (i+1) 52 := by
  have ne := beforeEnd entry.valid hi
  obtain ⟨l,g⟩ := r.readByte entry i hi
  obtain ⟨d,h⟩ := u.readID entry atRow lt i hi
  have left := l.trans (entry.fields.2 i hi)
  have right := d.trans data
  simp [BitVec.add_assoc] at left right g h
  refine ⟨?_,?_,?_⟩
  all_goals try apply BytesAt.mk
  all_goals simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, MemWidth.bytes, flags_adv, compare_z, show t.readReg64 .xzr = 0#64 from rfl,
      inv.pc, inv.live, inv.input, inv.output, inv.link, inv.count, inv.none, inv.same, inv.len,
      r.code, BitVec.add_assoc, inv.cursor, inv.acc,
      ne, g, h, left, right, BitVec.ofNat_add, delta]

theorem compareID {b : Word} {s t : State} {q : Request} {m : Memory} {p : Word} {n : Nat} {e : Entry} {idx i : Nat}
    (entry : CallBoundary b s q) (r : Ready b s q m) (u : Unseen s m idx)
    (atRow : p = record (s.readReg64 .x1) idx) (lt : idx < capacity)
    (inv : BytesAt b s t p n q m e i 52)
    (data : ∀ j < q.count, s.mem.read8 (p + BitVec.ofNat 64 j + 24) = e.data j)
    (left : Nat) (total : i + left = q.count) :
    let path := byteSites i left
    Located b t path ∧ observePath t path = byteTrace b (s.readReg64 .x0) p i left ∧
    BytesAt b s (roll t path) p n q m e q.count 92 := by
  induction left generalizing i t with
  | zero =>
    rw [Nat.add_zero] at total
    subst i
    refine ⟨?_,?_,?_⟩
    all_goals try apply BytesAt.mk
    all_goals simp [byteSites, byteTrace, compareBytes, Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, MemWidth.bytes, flags_adv, compare_z, show t.readReg64 .xzr = 0#64 from rfl,
      inv.pc, inv.live, inv.input, inv.output, inv.link, inv.count, inv.none, inv.same, inv.len,
      r.code, BitVec.add_assoc, inv.cursor, inv.acc, size]
  | succ left ih =>
    have hi : i < q.count := by omega
    obtain ⟨path,trace,nextByte⟩ := oneByte entry r u atRow lt inv hi (data i hi)
    obtain ⟨tail,seen,out⟩ := ih nextByte (by omega)
    change Located b t ([13, 14, 15, 16, 17, 18, 19, 20, 21, 22] ++ byteSites (i+1) left) ∧ _
    refine ⟨path.append tail, ?_, ?_⟩
    · change observePath t ([13, 14, 15, 16, 17, 18, 19, 20, 21, 22] ++ byteSites (i+1) left) = [((b + 52), []), ((b + 56), []), ((b + 60), []), ((b + 64), []), ((b + 68), [.read ((s.readReg64 .x0) + BitVec.ofNat 64 i + 8) 1]), ((b + 72), [.read (p + BitVec.ofNat 64 i + 24) 1]), ((b + 76), []), ((b + 80), []), ((b + 84), []), ((b + 88), [])] ++ byteTrace b (s.readReg64 .x0) p (i+1) left
      rw [observe_append, trace, seen]
    · change BytesAt b s (roll t ([13, 14, 15, 16, 17, 18, 19, 20, 21, 22] ++ byteSites (i+1) left)) p n q m e q.count 92
      rw [roll_append]
      exact out

end Libp2p.PromiseKeep.ARM64
