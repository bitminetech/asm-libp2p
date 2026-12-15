import Requirements.IdxDelRISCV64Equal
import Proofs.IdxDelRISCV64Verify
noncomputable section
namespace Libp2p.IdxDel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




def allowed (c : Call) (o : Observation) :=
  ∀ a n, o.data = some (a,n) → c.readable a n ∨ (n = 4 ∧ c.writable a)

def AllSafe (c : Call) (xs : List Observation) := ∀ o ∈ xs, allowed c o

theorem appendSafe {xs ys : List Observation} :
    AllSafe c (xs ++ ys) ↔ AllSafe c xs ∧ AllSafe c ys := List.forall_mem_append

theorem bytesSafe (e : Boundary c p s) {x : Entry} (hx : x ∈ c.q.target :: c.q.entries)
    (ptr : Word) (i n : Nat) (addr : ptr = row c.table c.q x+8+word i) (count : i+n ≤ 32) :
    AllSafe c (hashBytes c.base ptr n) := by
  induction n generalizing ptr i with
  | zero => simp [AllSafe,hashBytes,reduceTrace,allowed,event]
  | succ n ih =>
    rw [hashBytes,appendSafe]
    constructor
    · simp [AllSafe,byteTrace,allowed,event]
      exact (addr.symm ▸ readID e hx i (by omega))
    · apply ih _ (i+1) _ (by omega)
      simp [addr,word,BitVec.ofNat_add,BitVec.add_assoc]

theorem hashSafe (e : Boundary c p s) {x : Entry} (hx : x ∈ c.q.target :: c.q.entries) :
    AllSafe c (hashTrace c.base c.key (row c.table c.q x) x) := by
  rw [hashTrace,appendSafe,appendSafe]
  refine ⟨⟨?_,bytesSafe e hx _ 0 _ (by simp [word]) (by simpa using (row_fits e.valid hx).2)⟩,?_⟩
  · simp [AllSafe,initTrace,allowed,event]
    exact (readRow e hx)
  · generalize (64 : Nat) = n
    induction n with
    | zero => simp [AllSafe,rounds]
    | succ n ih =>
      rw [rounds,appendSafe]
      exact ⟨by simp [AllSafe,roundTrace,allowed,event],ih⟩

theorem nextSafe (c : Call) (i : Nat) : AllSafe c (nextTrace c.base c.key c.q i) := by
  unfold nextTrace
  split <;> simp [AllSafe,advanceTrace,wrapTrace,allowed,event]

theorem chooseSafe (c : Call) (h j o : Nat) : AllSafe c (decideTrace c.base h j o) := by
  unfold decideTrace
  split <;> split <;> try split
  all_goals simp [AllSafe,sideTrace,lowTrace,highTrace,stayTrace,wrapLowTrace,wrapHighTrace,allowed,event]

theorem probeSafe (e : Boundary c p s) (i : Nat) :
    AllSafe c (probeTrace c.base (cell c.state (pos c.q i))) := by
  simp [AllSafe,probeTrace,allowed,event]
  exact .inl (readSlot e (pos_lt e.valid i))

theorem repairSafe (e : Boundary c p s) (i hole : Nat) (xs : List Entry) (hh : hole < c.q.slots)
    (sub : ∀ x ∈ xs, x ∈ c.q.target :: c.q.entries) :
    AllSafe c (repairTrace c.base c.state c.key c.table c.q i hole xs) := by
  induction xs generalizing i hole with
  | nil =>
    rw [repairTrace,appendSafe,appendSafe]
    refine ⟨⟨probeSafe e _,by simp [AllSafe,endTrace,allowed,event]⟩,?_⟩
    simp [AllSafe,clearTrace,allowed,event]
    exact .inr ⟨_,hh,rfl⟩
  | cons x xs ih =>
    have hx := sub x (by simp)
    have tail : ∀ a ∈ xs, a ∈ c.q.target :: c.q.entries :=
      fun _ ha => sub _ (List.mem_cons_of_mem _ ha)
    rw [repairTrace,appendSafe,appendSafe,appendSafe,appendSafe,appendSafe]
    refine ⟨⟨⟨⟨⟨probeSafe e _,by simp [AllSafe,occupiedTrace,allowed,event]⟩,
      hashSafe e hx⟩,by simp [AllSafe,checkTrace,allowed,event]⟩,chooseSafe c _ _ _⟩,?_⟩
    split
    · rw [appendSafe,appendSafe]
      refine ⟨⟨?_,nextSafe c i⟩,ih _ _ (pos_lt e.valid i) tail⟩
      simp [AllSafe,moveTrace,allowed,event]
      exact .inr ⟨_,hh,rfl⟩
    · rw [appendSafe]
      exact ⟨nextSafe c _,ih _ _ hh tail⟩

theorem eraseSafe (e : Boundary c p s) (i : Nat) (xs : List Entry)
    (sub : ∀ x ∈ xs, x ∈ c.q.target :: c.q.entries) :
    AllSafe c (eraseTrace c.base c.state c.key c.table c.q i xs) := by
  induction xs generalizing i with
  | nil =>
    rw [eraseTrace,appendSafe]
    exact ⟨probeSafe e _,by simp [AllSafe,endTrace,allowed,event]⟩
  | cons x xs ih =>
    have tail : ∀ a ∈ xs, a ∈ c.q.target :: c.q.entries :=
      fun _ ha => sub _ (List.mem_cons_of_mem _ ha)
    rw [eraseTrace,appendSafe,appendSafe,appendSafe]
    refine ⟨⟨⟨probeSafe e _,by simp [AllSafe,occupiedTrace,allowed,event]⟩,
      by simp [AllSafe,matchTrace,allowed,event]⟩,?_⟩
    split
    · rw [appendSafe,appendSafe]
      exact ⟨⟨by simp [AllSafe,beginTrace,allowed,event],nextSafe c _⟩,
        repairSafe e _ _ _ (pos_lt e.valid i) tail⟩
    · rw [appendSafe]
      exact ⟨nextSafe c _,ih _ tail⟩

theorem safe (e : Boundary c p s) : Safe c := by
  change AllSafe c (events c)
  rw [events,publicTrace,appendSafe,appendSafe,appendSafe,appendSafe]
  refine ⟨⟨⟨⟨?_,hashSafe e (by simp)⟩,by simp [AllSafe,foundHomeTrace,allowed,event]⟩,
    eraseSafe e _ _ (fun _ hx => List.mem_cons_of_mem _ hx)⟩,by simp [AllSafe,finishTrace,allowed,event]⟩
  simp [AllSafe,startTrace,allowed,event]
  refine ⟨?_,?_,?_⟩
  · simpa [word] using readHeader e (i:=0) (by decide)
  · simpa [word] using readHeader e (i:=1) (by decide)
  · simpa [word] using readHeader e (i:=2) (by decide)

end Libp2p.IdxDel.RISCV64
