import Proofs.QAckedRISCV64Regions
import Requirements.QAckedRISCV64Equal

namespace Libp2p.QAcked.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Handle.RISCV64 (Machine)
open QStreamOf.RISCV64 (Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable [placement : Placement] {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 48}


theorem wrapperGrant (e : Entry c p s saved) (k : Fin 48)
    (ok : k.val = 25 ∨ k.val = 31 → c.lookup.result ≠ 0) : Granted c (eventAt c k) := by
  intro wr a n data
  simp only [eventAt] at data
  split at data
  · simp only [Option.some.injEq,Prod.mk.injEq] at data
    obtain ⟨rfl,rfl,rfl⟩ := data
    exact ⟨rfl,.inl ⟨_,rfl⟩⟩
  split at data
  · simp only [Option.some.injEq,Prod.mk.injEq] at data
    obtain ⟨rfl,rfl,rfl⟩ := data
    exact .inl (slot_span e _)
  split at data <;> simp only [Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data
  all_goals obtain ⟨rfl,rfl,rfl⟩ := data
  · exact .inr (.inr (fun i hi => VarintLength.RISCV64.region_contains_offset (ackRegion c)
      (e.valid _ (by simp [regions])) i (by change _ < 16;omega)))
  · exact ⟨rfl,.inl ⟨14,rfl⟩⟩
  · exact .inl (slot_span e 15)
  · exact .inr (.inl (flight_span e (ok (.inl (by assumption)))))
  · exact .inr (.inr (bytes_span (e.valid _ (by simp [regions])) 8 8 (by change 8+8 ≤ 16;decide)))
  · exact ⟨rfl,.inr ⟨ok (.inr (by assumption)),rfl⟩⟩

theorem childGrant (e : Entry c p s saved) {ev : Observation}
    (seen : ev ∈ QStreamOf.RISCV64.trace c.leaf) : Granted c ev := by
  intro wr a n data
  obtain ⟨site, member, rfl⟩ := List.mem_map.mp seen
  have permitted : (site = 9 → c.lookup.key < c.lookup.geometry.count) ∧
      (site = 16 → c.lookup.index.toNat < c.lookup.geometry.count) ∧
      (site = 18 → c.lookup.index.toNat < c.lookup.geometry.count ∧ c.lookup.live ≠ 0) := by
    change site ∈ QStreamOf.RISCV64.path c.leaf at member
    unfold QStreamOf.RISCV64.path at member
    simp only [Call.leaf] at member
    by_cases m : c.lookup.key < c.lookup.geometry.count <;>
      by_cases r : c.lookup.index.toNat < c.lookup.geometry.count <;>
      by_cases a : c.lookup.live = 0#32 <;> by_cases k : c.lookup.id = c.lookup.handle <;>
      refine ⟨?_, ?_, ?_⟩ <;> intro eq <;> subst site <;>
        simp [m, r, a, k] at member <;> simp_all
  obtain ⟨index,fit⟩ := site
  have choices : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 ∨ index = 6 ∨ index = 7 ∨ index = 8 ∨ index = 9 ∨ index = 10 ∨ index = 11 ∨ index = 12 ∨ index = 13 ∨ index = 14 ∨ index = 15 ∨ index = 16 ∨ index = 17 ∨ index = 18 ∨ index = 19 ∨ index = 20 ∨ index = 21 ∨ index = 22 ∨ index = 23 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [QStreamOf.RISCV64.expectedEvent,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data
  all_goals obtain ⟨rfl,rfl,rfl⟩ := data
  · exact (lookupReads e .input).2
  · exact (lookupReads e .count).2
  · exact (lookupReads e .map).2
  · exact (lookupReads e (.index (permitted.1 rfl))).2
  · exact (lookupReads e .start).2
  · exact (lookupReads e (.live (permitted.2.1 rfl))).2
  · obtain ⟨r,live⟩ := permitted.2.2 rfl
    exact (lookupReads e (.id r live)).2
  · exact ⟨rfl,.inl ⟨15,rfl⟩⟩

theorem grants (e : Entry c p s saved) : ∀ ev ∈ trace c, Granted c ev := by
  intro ev member
  rcases List.mem_append.mp member with first|last
  · rcases List.mem_append.mp first with setup|inside
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp setup
      have small : ∀ i ∈ setupPath, i.val < 22 := by decide +kernel
      have := small k hk
      exact wrapperGrant e k (by omega)
    · exact childGrant e inside
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp last
    apply wrapperGrant e k
    intro h miss
    rw [finishPath,if_pos miss] at hk
    have bounds : ∀ i ∈ ([22,23] ++ [] ++ [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] : List (Fin 48)),
      i.val ≠ 25 ∧ i.val ≠ 31 := by decide +kernel
    have := bounds k hk
    omega

end Libp2p.QAcked.RISCV64
