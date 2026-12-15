import Proofs.PeerTopicRISCV64Ready
noncomputable section
namespace Libp2p.PeerTopic.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem fillSafe (hf : fits c.q) (i n : Nat) (bound : i + n = c.q.n)
    (f : Footprint c p s t) :
    Footprint c p s (fill c.q (storeByte p) (c.dst+40) i t n) := by
  induction n generalizing t i with
  | zero => exact f
  | succ n ih =>
    rw [fill]
    apply ih (i+1) (by omega)
    intro a ha
    have ok : c.owned (c.dst+40+word i) := .inr ⟨hf,i,by omega,rfl⟩
    have neq : (p.physical (c.dst+40+word i)).toNat ≠ a.toNat :=
      fun eq => ha _ ok (BitVec.eq_of_toNat_eq eq.symm)
    simp only [storeByte,VarintLength.RISCV64.patchByte,Std.ExtHashMap.getElem?_insert,
      displacement,beq_iff_eq,neq,if_false]
    exact f a ha

theorem footprint (e : Boundary c p s) : Footprint c p s (result c p s) := by
  unfold result reference
  split
  · rename_i hf
    apply fillSafe hf 0 c.q.n (by omega)
    unfold header
    repeat' apply footprintStep e _ (by simp [Call.writable,Call.dst,hf])
    exact fun _ _ => rfl
  · exact fun _ _ => rfl

theorem bodyLength (c : Call) (i n : Nat) : (body c i n).length = 3 + 7*n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [body,List.length_append,ih]
    simp
    omega

theorem bound (c : Call) : (events c).length ≤ 40 + 7*c.q.n := by
  unfold events
  split <;> simp [bodyLength] <;> omega

def allowed (c : Call) (o : Observation) := ∀ a n, o.data = some (a,n) → c.readable a n

theorem bodySafe (hf : fits c.q) (i n : Nat) (bound : i + n = c.q.n) :
    ∀ o ∈ body c i n, allowed c o := by
  induction n generalizing i with
  | zero => simp [body,allowed,event]
  | succ n ih =>
    have inside : i < c.q.n := by omega
    rw [body,List.forall_mem_append]
    refine ⟨?_,ih (i+1) (by omega)⟩
    simp [allowed,event]
    exact ⟨.inr ⟨rfl,.inl ⟨i,inside,rfl⟩⟩,.inr ⟨rfl,.inr ⟨hf,i,inside,rfl⟩⟩⟩

theorem safe (c : Call) : Safe c := by
  change ∀ o ∈ events c, allowed c o
  rw [events]
  split
  · rename_i hf
    rw [List.forall_mem_append]
    refine ⟨?_,bodySafe hf 0 c.q.n (by omega)⟩
    simp [allowed,event,Call.readable,Call.writable,hf]
  · simp [allowed,event,Call.readable]

end Libp2p.PeerTopic.RISCV64
