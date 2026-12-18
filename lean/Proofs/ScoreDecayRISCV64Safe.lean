import Proofs.ScoreDecayRISCV64Verified
noncomputable section
namespace Libp2p.ScoreDecay.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte)
variable {v w : Store} {m n : Machine}


theorem safeAndSize (c : Call) (k : Edge) (h : k.ok c.q) :
    Safe c k ∧ (traceAt c.base c.state c.frame c.q k).length ≤ 16 ∧
    (k.work c.q).length ≤ 1 := by
  cases k with
  | start =>
    refine ⟨?_,by simp [traceAt,Edge.work]⟩
    simp [Safe,traceAt,event]
    exact ⟨.inl ⟨0,by decide,by decide,by simp [word]⟩,
      .inl ⟨8,by decide,by decide,rfl⟩,
      .inl ⟨16,by decide,by decide,rfl⟩,
      .inl ⟨24,by decide,by decide,rfl⟩,
      .inl ⟨32,by decide,by decide,rfl⟩,
      .inl ⟨40,by decide,by decide,rfl⟩,
      .inl ⟨48,by decide,by decide,rfl⟩,
      .inr ⟨_,⟨_,.peers⟩,rfl⟩,
      .inr ⟨_,⟨_,.peerCount⟩,rfl⟩,
      .inr ⟨_,⟨_,.rows⟩,rfl⟩⟩
  | exit =>
    refine ⟨?_,by simp [traceAt,Edge.work]⟩
    simp [Safe,traceAt,event]
    exact ⟨.inl ⟨48,by decide,by decide,rfl⟩,
      .inl ⟨40,by decide,by decide,rfl⟩,
      .inl ⟨32,by decide,by decide,rfl⟩,
      .inl ⟨24,by decide,by decide,rfl⟩,
      .inl ⟨16,by decide,by decide,rfl⟩,
      .inl ⟨8,by decide,by decide,rfl⟩,
      .inl ⟨0,by decide,by decide,by simp [word]⟩⟩
  | unused i =>
    refine ⟨?_,by simp [traceAt,Edge.work]⟩
    obtain ⟨hi,_⟩ := h
    simp [Safe,traceAt,event]
    exact ⟨.inr ⟨_,⟨_,(.header i hi)⟩,rfl⟩,
      .inr ⟨_,⟨_,.topicCount⟩,rfl⟩⟩
  | live i =>
    refine ⟨?_,by simp [traceAt,Edge.work]⟩
    obtain ⟨hi,_⟩ := h
    simp [Safe,traceAt,event]
    exact ⟨.inr ⟨_,⟨_,(.header i hi)⟩,rfl⟩,
      .inr ⟨_,⟨_,.topics⟩,rfl⟩,
      .inr ⟨_,⟨_,.topicCount⟩,rfl⟩⟩
  | absent i j =>
    refine ⟨?_,by simp [traceAt,Edge.work]⟩
    obtain ⟨_,hj,_⟩ := h
    simp [Safe,traceAt,event]
    exact .inr ⟨_,⟨_,(.used j hj)⟩,rfl⟩
  | unscored i j =>
    refine ⟨?_,by simp [traceAt,Edge.work]⟩
    obtain ⟨_,hj,_⟩ := h
    simp [Safe,traceAt,event]
    exact ⟨.inr ⟨_,⟨_,(.used j hj)⟩,rfl⟩,
      .inr ⟨_,⟨_,(.flags j hj)⟩,by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩⟩
  | disabled i j =>
    refine ⟨?_,by simp [traceAt,Edge.work]⟩
    obtain ⟨_,hj,_⟩ := h
    simp [Safe,traceAt,event]
    exact ⟨.inr ⟨_,⟨_,(.used j hj)⟩,rfl⟩,
      .inr ⟨_,⟨_,(.flags j hj)⟩,by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩,
      .inr ⟨_,⟨_,.scoring⟩,rfl⟩⟩
  | enabled i j =>
    refine ⟨?_,by simp [traceAt,Edge.work]⟩
    obtain ⟨_,hj,_⟩ := h
    simp [Safe,traceAt,event]
    exact ⟨.inr ⟨_,⟨_,(.used j hj)⟩,rfl⟩,
      .inr ⟨_,⟨_,(.flags j hj)⟩,by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩,
      .inr ⟨_,⟨_,.scoring⟩,rfl⟩⟩
  | p2 i j =>
    refine ⟨?_,by simp [traceAt,Edge.work]⟩
    simp [Safe,traceAt,event]
  | p3 i j =>
    refine ⟨?_,by simp [traceAt,Edge.work]⟩
    simp [Safe,traceAt,event]
  | p3b i j =>
    refine ⟨?_,by simp [traceAt,Edge.work]⟩
    simp [Safe,traceAt,event]
  | p4 i j =>
    refine ⟨?_,by simp [traceAt,Edge.work]⟩
    simp [Safe,traceAt,event]
  | more i j =>
    refine ⟨?_,by simp [traceAt,Edge.work]⟩
    simp [Safe,traceAt,event]
  | p7 i =>
    refine ⟨?_,by simp [traceAt,Edge.work]⟩
    simp [Safe,traceAt,event]
  | jump i =>
    refine ⟨?_,by simp [traceAt,Edge.work]⟩
    simp [Safe,traceAt,event]
  | bump i =>
    refine ⟨?_,by simp [traceAt,Edge.work]⟩
    simp [Safe,traceAt,event]

theorem safe (c : Call) (p : Mapping) (k : Edge) (h : k ∈ route c.q) :
    Safe c k ∧ Bounded c p k := by
  have ok := (routePlan c.q).1.guard h
  obtain ⟨checked,len,calls⟩ := safeAndSize c k ok
  refine ⟨checked,len,calls,?_⟩
  intro j hj
  refine ⟨slotOf ok hj,?_⟩
  intro w t u g
  obtain ⟨_,_,_,_,_,limit⟩ := Decay.RISCV64.equal.termination _ _ _ g.entry
  exact limit

end Libp2p.ScoreDecay.RISCV64
