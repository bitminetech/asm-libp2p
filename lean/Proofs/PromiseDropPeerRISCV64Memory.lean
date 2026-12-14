import Proofs.PromiseDropPeerRISCV64Schedule
import Proofs.ShellPollSetRISCV64Boundary

noncomputable section
namespace Libp2p.PromiseDropPeer.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites address_offset region_contains_offset)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {c : Call} {p : Mapping} {s t u v : Machine}


def RowsSame (c : Call) (p : Mapping) (m : Machine) (cursor : Address) (n : Nat) : Prop :=
  ∀ i < n, mappedBytes (p.view m) (record cursor i) 8 = c.original (record cursor i)

def Rows (c : Call) (cursor : Address) (n : Nat) : Prop :=
  ∀ i < n, c.writable (record cursor i)

def RowsApart (cursor : Word) (n : Nat) : Prop :=
  ∀ left right, left < right → right < n → ∀ j k : Fin 8,
    record cursor right + BitVec.ofNat 64 j.val ≠ record cursor left + BitVec.ofNat 64 k.val

theorem capacitySeparation (cursor : Word) : RowsApart cursor capacity := by
  intro left right ordered bound j k equality
  have offsets : BitVec.ofNat 64 (right * recordBytes + j.val) =
      BitVec.ofNat 64 (left * recordBytes + k.val) := by
    simp only [record, BitVec.add_assoc, ← BitVec.ofNat_add] at equality
    have rotation (x : Word) : cursor + x - cursor = x := by
      rw [BitVec.add_comm cursor, BitVec.add_sub_cancel]
    simpa only [rotation] using congrArg (fun x : Word => x - cursor) equality
  have offsetBound : right * recordBytes + j.val < 2^64 := by
    have hj := j.isLt
    unfold recordBytes capacity at *
    omega
  have leftBound : left * recordBytes + k.val < 2^64 := by
    have hk := k.isLt
    unfold recordBytes capacity at *
    omega
  have equalNaturals := congrArg BitVec.toNat offsets
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt offsetBound, Nat.mod_eq_of_lt leftBound] at equalNaturals
  have apart := separated_fields ordered
  have hk := k.isLt
  unfold recordBytes peerBytes at *
  omega

theorem record_zero (p : Word) : record p 0 = p := by simp [record]

theorem shift_row (p : Word) (n : Nat) : record (p + 56) n = record p (n + 1) := by
  rw [record_succ]
  simp only [record, BitVec.add_assoc]
  congr 1
  exact BitVec.add_comm _ _


variable {cursor : Address} {n : Nat}

theorem Rows.head (rows : Rows c cursor (n+1)) : c.writable cursor := by
  simpa only [record_zero] using rows 0 (Nat.zero_lt_succ _)

theorem Rows.tail (rows : Rows c cursor (n+1)) : Rows c (cursor + 56) n := by
  intro i hi
  rw [shift_row]
  exact rows _ (Nat.succ_lt_succ hi)

theorem RowsApart.tail (apart : RowsApart cursor (n+1)) : RowsApart (cursor + 56) n := by
  intro i j ij hj a b
  rw [shift_row,shift_row]
  exact apart _ _ (Nat.succ_lt_succ ij) (Nat.succ_lt_succ hj) a b

theorem RowsApart.first (apart : RowsApart cursor (n+1)) (i : Nat) (hi : i < n) (a b : Fin 8) :
    record (cursor + 56) i + BitVec.ofNat 64 a.val ≠ cursor + BitVec.ofNat 64 b.val := by
  rw [shift_row]
  simpa only [record_zero] using apart 0 (i+1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hi) a b

theorem readOther (e : Entry c p s) {a b : Address} (wa : c.writable a) (wb : c.writable b)
    (apart : ∀ i j : Fin 8, b + BitVec.ofNat 64 i.val ≠ a + BitVec.ofNat 64 j.val) :
    mappedBytes (p.view (patchWord t (p.physical a) vacant)) b 8 = mappedBytes (p.view t) b 8 := by
  apply e.unchanged wa
  intro i hi j hj
  exact e.injectiveState _ _ (e.writableSpan wb i hi) (e.writableSpan wa j hj)
    (apart ⟨i,hi⟩ ⟨j,hj⟩)

theorem RowsSame.tail (same : RowsSame c p t cursor (n+1)) (e : Entry c p s)
    (rows : Rows c cursor (n+1)) (apart : RowsApart cursor (n+1)) :
    RowsSame c p (if c.original cursor = c.key then patchWord t (p.physical cursor) vacant else t)
      (cursor + 56) n := by
  intro i hi
  have prev := same (i+1) (Nat.succ_lt_succ hi)
  rw [← shift_row] at prev
  split
  · exact (readOther e rows.head (rows.tail i hi) (apart.first i hi)).trans prev
  · exact prev

theorem sweep_mem (c : Call) (p : Mapping) (cursor : Address) (n : Nat)
    (same : t.mem = u.mem) : (sweep c p cursor n t).mem = (sweep c p cursor n u).mem := by
  induction n generalizing cursor t u with
  | zero => exact same
  | succ n ih =>
    rw [sweep,sweep]
    apply ih
    split
    · exact VarintLength.RISCV64.patchWord_mem_congr _ _ _ _ same
    · exact same

theorem sweep_read (e : Entry c p s) (t : Machine) (rows : Rows c cursor n)
    {a : Address} (wa : c.writable a)
    (apart : ∀ i < n, ∀ j k : Fin 8, a + BitVec.ofNat 64 j.val ≠ record cursor i + BitVec.ofNat 64 k.val) :
    mappedBytes (p.view (sweep c p cursor n t)) a 8 = mappedBytes (p.view t) a 8 := by
  induction n generalizing cursor t with
  | zero => rfl
  | succ n ih =>
    have h := apart 0 (Nat.zero_lt_succ _)
    rw [record_zero] at h
    rw [sweep,ih _ rows.tail (fun i hi j k => by rw [shift_row]; exact apart _ (Nat.succ_lt_succ hi) j k)]
    split
    · exact readOther e rows.head wa h
    · rfl

theorem sweep_correct (e : Entry c p s) (rows : Rows c cursor n) (apart : RowsApart cursor n)
    (same : RowsSame c p t cursor n) :
    ∀ i < n, mappedBytes (p.view (sweep c p cursor n t)) (record cursor i) 8 =
      afterDeparture c.key (c.original (record cursor i)) := by
  induction n generalizing cursor t with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rw [sweep]
    cases i with
    | zero =>
      rw [record_zero, sweep_read e _ rows.tail rows.head (fun i hi j k => (apart.first i hi k j).symm)]
      have value := same 0 (Nat.zero_lt_succ _)
      rw [record_zero] at value
      unfold afterDeparture
      split
      · exact MplexHeader.RISCV64.mapped_saved_word p t cursor vacant (e.contiguous _ rows.head)
      · exact value
    | succ i =>
      rw [← shift_row]
      exact ih rows.tail apart.tail (same.tail e rows apart) i (Nat.lt_of_succ_lt_succ hi)

theorem sweep_frame (e : Entry c p s) (t : Machine) (rows : Rows c cursor n)
    (a : Address) (outside : ∀ b, c.state.Contains b → p.physical b ≠ a) :
    (sweep c p cursor n t).mem[a.toNat]? = t.mem[a.toNat]? := by
  induction n generalizing cursor t with
  | zero => rfl
  | succ n ih =>
    rw [sweep, ih _ rows.tail]
    split
    · apply ShellPollSet.RISCV64.patchWord_outside
      intro i hi
      change a ≠ address (p.physical cursor) i
      rw [← e.contiguous _ rows.head i hi]
      exact (outside _ (e.writableSpan rows.head i hi)).symm
    · rfl

theorem allRows (c : Call) : Rows c c.table capacity := fun i hi => ⟨i,hi,rfl⟩

end Libp2p.PromiseDropPeer.RISCV64
