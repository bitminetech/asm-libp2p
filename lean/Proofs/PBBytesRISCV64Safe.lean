import Proofs.PBBytesRISCV64Frame
noncomputable section
namespace Libp2p.PBBytes.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open VarintLength.RISCV64 (patchByte)
open MsPut.RISCV64 (writeByte)

def Good (c : Call) (trace : List Observation) : Prop :=
  ∀ o ∈ trace, ∀ a n, o.data = some (a,n) → c.allowed a n

theorem Good.append {xs ys : List Observation} (l : Good c xs) (r : Good c ys) :
    Good c (xs ++ ys) := by
  intro o ho
  exact (List.mem_append.mp ho).elim (l _) (r _)

theorem varLength0 (c : Call) (d : Word) (n : Nat) :
    (varTrace (more0 c) (last0 c) d n).length = 6*n + 3 := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => simp [varTrace,ih,more0]; omega

theorem varGood0 (d : Word) (n : Nat) (dst : PBBytes.Span c.payload d (n+1)) :
    Good c (varTrace (more0 c) (last0 c) d n) := by
  induction n generalizing d with
  | zero =>
    have hd : c.allowed d 1 := .inr (.inr ⟨rfl,dst.first (by omega)⟩)
    simp [varTrace,last0,Good,event,hd]
  | succ n ih =>
    rw [varTrace]
    refine Good.append ?_ (ih _ (dst.rest (Nat.le_refl _)))
    have hd : c.allowed d 1 := .inr (.inr ⟨rfl,dst.first (by omega)⟩)
    simp [more0,Good,event,hd]

theorem wireGood0 (d v : Word) (dst : PBBytes.Span c.payload d (wire v).length) :
    Good c (varTrace (more0 c) (last0 c) d ((wire v).length-1)) := by
  apply varGood0
  rw [Nat.sub_add_cancel (show 1 ≤ (wire v).length by
    rw [wire_eq]; exact digits _ _ (allFit v) (by decide))]
  exact dst

theorem varLength1 (c : Call) (d : Word) (n : Nat) :
    (varTrace (more1 c) (last1 c) d n).length = 6*n + 3 := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => simp [varTrace,ih,more1]; omega

theorem varGood1 (d : Word) (n : Nat) (dst : PBBytes.Span c.payload d (n+1)) :
    Good c (varTrace (more1 c) (last1 c) d n) := by
  induction n generalizing d with
  | zero =>
    have hd : c.allowed d 1 := .inr (.inr ⟨rfl,dst.first (by omega)⟩)
    simp [varTrace,last1,Good,event,hd]
  | succ n ih =>
    rw [varTrace]
    refine Good.append ?_ (ih _ (dst.rest (Nat.le_refl _)))
    have hd : c.allowed d 1 := .inr (.inr ⟨rfl,dst.first (by omega)⟩)
    simp [more1,Good,event,hd]

theorem wireGood1 (d v : Word) (dst : PBBytes.Span c.payload d (wire v).length) :
    Good c (varTrace (more1 c) (last1 c) d ((wire v).length-1)) := by
  apply varGood1
  rw [Nat.sub_add_cancel (show 1 ≤ (wire v).length by
    rw [wire_eq]; exact digits _ _ (allFit v) (by decide))]
  exact dst

theorem payloadLength (c : Call) (a d : Word) (n : Nat) :
    (payloadTrace (copyStep c) a d n).length = 7*n := by
  induction n generalizing a d with
  | zero => rfl
  | succ n ih => simp [payloadTrace,ih,copyStep]; omega

theorem payloadGood (a d : Word) (n : Nat) (src : PBBytes.Span (Source c) a n)
    (dst : PBBytes.Span c.payload d n) : Good c (payloadTrace (copyStep c) a d n) := by
  induction n generalizing a d with
  | zero => simp [Good,payloadTrace]
  | succ n ih =>
    rw [payloadTrace]
    refine Good.append ?_ (ih _ _ (src.rest (Nat.le_refl _)) (dst.rest (Nat.le_refl _)))
    have hd : c.allowed d 1 := .inr (.inr ⟨rfl,dst.first (by omega)⟩)
    have ha : c.allowed a 1 := .inl (.inr ⟨rfl,src.first (by omega)⟩)
    simp [copyStep,Good,event,hd,ha]

theorem bound (c : Call) : (events c).length ≤ 200 + 8*c.q.count := by
  have := wire_bound c.q.key
  have hv := wire_bound c.q.value
  simp only [events,List.length_append,varLength0,varLength1,payloadLength]
  simp [startTrace,load0,load1,finishTrace]
  omega

theorem ranges (c : Call) :
    PBBytes.Span c.payload c.dst (wire c.q.key).length ∧
    PBBytes.Span c.payload (keyEnd c) (wire c.q.value).length ∧
    PBBytes.Span c.payload (body c) c.q.count ∧ PBBytes.Span (Source c) c.src c.q.count := by
  have dst : PBBytes.Span c.payload c.dst c.q.total := fun i hi => ⟨i,hi,rfl⟩
  have dn := dst.slice (wire c.q.key).length ((wire c.q.value).length+c.q.count)
    (by unfold Request.total; omega)
  exact ⟨fun i hi => dst i (by unfold Request.total; omega),fun i hi => dn i (by omega),
    dn.slice _ _ (Nat.le_refl _),fun i hi => ⟨i,hi,rfl⟩⟩

theorem safe (c : Call) : Safe c := by
  obtain ⟨dk,dv,dx,src⟩ := ranges c
  have first : Good c (startTrace c) := by simp [Good,startTrace,event,Call.allowed,Call.readable]
  have a : Good c (load0 c) := by simp [Good,load0,event,Call.allowed,Call.readable]
  have b : Good c (load1 c) := by simp [Good,load1,event,Call.allowed,Call.readable]
  have last : Good c (finishTrace c) := by simp [Good,finishTrace,event,Call.allowed,Call.writable]
  exact (((((first.append (wireGood0 _ _ dk)).append a).append (wireGood1 _ _ dv)).append b).append
    (payloadGood _ _ _ src dx)).append last

end Libp2p.PBBytes.RISCV64
