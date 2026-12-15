import Proofs.TopicGetScanRISCV64Call
import Proofs.TopicFindAccess
namespace Libp2p.TopicGet.Scan.RISCV64
open Libp2p.TopicFind
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64
  (patchByte applyPeerWrites view_patch_peer address_offset region_contains_offset)
open Libp2p.ShellPollSet.RISCV64 (patchWord_outside)
set_option maxRecDepth 4500
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

theorem searchBound (base state query : Address) (q : Request) :
    (headerTrace base state query ++ loopTrace base (proposal query q) (record state q 0) (name q) q.entries).length ≤ (8 * q.count + 11) * q.entries.length + 15 := by
  have len := scan_bound (name q) (proposal query q) [event base 7,event base 25]
    (fun p => [event base 7,event base 8 (some (p+16,8)),event base 9 (some (p,8)),event base 10,event base 11,event base 12]) [event base 13] [event base 14]
    (fun l r => [event base 15,event base 16,event base 17 (some (l,1)),event base 18 (some (r,1)),event base 19]) [event base 20,event base 21] [event base 22,event base 23,event base 24] 8 11
    (fun _ _ => Nat.le_refl _) (fun _ => Nat.le_refl _) (record state q 0) (q.entries.map Entry.name)
  rw [name_length,List.length_map] at len
  change (loopTrace base (proposal query q) (record state q 0) (name q) q.entries).length ≤
    (8 * q.count + 11) * q.entries.length + 2 at len
  simp only [headerTrace,List.length_append,List.length_cons,List.length_nil]
  omega

private theorem fieldSpan (address : Address) (extent offset width : Nat)
    (valid : (⟨address,extent⟩ : Region).Valid) (fits : offset + width ≤ extent) :
    Span ⟨address,extent⟩ (address + BitVec.ofNat 64 offset) width := by
  intro i inside
  rw [address_offset]
  exact region_contains_offset _ valid _ (show offset + i < extent by omega)

theorem accesses {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (entry : Boundary p s base state query out stop q)
    (o : Observation) (seen : o ∈ headerTrace base state query ++ loopTrace base (proposal query q) (record state q 0) (name q) q.entries) (a : Address) (n : Nat)
    (data : o.data = some (a,n)) :
    Borrowed q state query a n ∧ (Span ⟨state,q.extent⟩ a n ∨ Span ⟨query,272⟩ a n) := by
  have first := seen
  · rcases List.mem_append.mp first with pre|loop
    · have size := entry.valid.header
      simp [headerTrace] at pre
      rcases pre with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
      all_goals obtain ⟨rfl,rfl⟩ := data
      · exact ⟨.header,.inl (fieldSpan state _ 1344 8 entry.stateExtent (by omega))⟩
      · exact ⟨.count,.inl (fieldSpan state _ 1352 8 entry.stateExtent (by omega))⟩
      · exact ⟨.head,.inr (by simpa using fieldSpan query _ 0 8 entry.queryExtent (by decide))⟩
    · unfold loopTrace at loop
      rcases scan_mem entry.valid loop with quiet|⟨i,inside,row⟩|⟨i,inside,k,lim,cap,bytes⟩
      · simp at quiet
        rcases quiet with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
      · have bound := record_bound entry.valid inside
        simp at row
        rcases row with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
        all_goals obtain ⟨rfl,rfl⟩ := data
        · refine ⟨.length i inside,.inl ?_⟩
          simpa [record,BitVec.ofNat_add,BitVec.add_assoc] using
            fieldSpan state _ (q.table + i * 456 + 16) 8 entry.stateExtent (by omega)
        exact ⟨.row i inside,.inl (fieldSpan state _ (q.table + i * 456) 8 entry.stateExtent (by omega))⟩
      · have bound := record_bound entry.valid inside
        have size := count_bound entry.valid
        simp at bytes
        rcases bytes with rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
        all_goals obtain ⟨rfl,rfl⟩ := data
        · refine ⟨.input k lim,.inr ?_⟩
          simpa [proposal,BitVec.ofNat_add,BitVec.add_assoc] using
            fieldSpan query _ (8 + k) 1 entry.queryExtent (by omega)
        · refine ⟨.byte i k inside cap,.inl ?_⟩
          simpa [record,BitVec.ofNat_add,BitVec.add_assoc] using
            fieldSpan state _ (q.table + i * 456 + 24 + k) 1 entry.stateExtent (by omega)

end Libp2p.TopicGet.Scan.RISCV64
