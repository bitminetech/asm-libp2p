import Proofs.PeerScoreRISCV64IpCountCall
import Requirements.PeerScoreRISCV64Access

namespace Libp2p.IpCount.RISCV64
open Discv5.Baseline
open Libp2p.VarintLength.RISCV64 (address_offset)
set_option maxHeartbeats 1500000 in
private theorem checkedData {base state query : Address} {table count : Nat} (index : Fin count)
    (opened samePeer high family : Bool) {o : Observation} {a : Address} {n : Nat}
    (seen : o ∈ checkedTrace base (state + BitVec.ofNat 64 (table + index.val * stride)) opened samePeer high family)
    (data : o.data = some (a,n)) : Borrowed state query table count a n := by
  let address := state + BitVec.ofNat 64 (table + index.val * stride)
  have listed : o ∈ [event base 8, event base 9 (some (address+4#64,4)), event base 10,
      event base 11 (some (address+96#64,8)), event base 12,
      event base 13 (some (address+104#64,8)), event base 14,
      event base 15 (some (address+112#64,8)), event base 16, event base 17] := by
    unfold checkedTrace at seen
    repeat' split at seen
    all_goals simp only [address, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at seen ⊢
    all_goals grind only
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [event] at data
  · obtain ⟨rfl,rfl⟩ := data
    change Borrowed state query table count
      (state + BitVec.ofNat 64 (table + index.val * stride) + BitVec.ofNat 64 4) 4
    rw [address_offset]
    exact .phase index
  · obtain ⟨rfl,rfl⟩ := data
    change Borrowed state query table count
      (state + BitVec.ofNat 64 (table + index.val * stride) + BitVec.ofNat 64 96) 8
    rw [address_offset]
    exact .peer index
  · obtain ⟨rfl,rfl⟩ := data
    change Borrowed state query table count
      (state + BitVec.ofNat 64 (table + index.val * stride) + BitVec.ofNat 64 104) 8
    rw [address_offset]
    exact .peerHigh index
  · obtain ⟨rfl,rfl⟩ := data
    change Borrowed state query table count
      (state + BitVec.ofNat 64 (table + index.val * stride) + BitVec.ofNat 64 112) 8
    rw [address_offset]
    exact .peerFamily index

private theorem scanData {base state query : Address} {key : Key} {table count : Nat} (rows : List Entry)
    (index : Nat) (layout : index + rows.length = count) {o : Observation} {a : Address} {n : Nat}
    (seen : o ∈ scanTrace base state key (table + index * stride) rows)
    (data : o.data = some (a,n)) : Borrowed state query table count a n := by
  induction rows generalizing index with
  | nil =>
    simp [scanTrace] at seen
    subst o
    simp [event] at data
  | cons row rows ih =>
    have indexBound : index < count := by simp only [List.length_cons] at layout; omega
    have next : index+1+rows.length = count := by simp only [List.length_cons] at layout; omega
    have step : table + index * stride + stride = table + (index+1) * stride := by
      simp [Nat.add_mul, Nat.add_assoc]
    let cursor := table + index * stride
    let rest := retryTrace base ++ scanTrace base state key (cursor+stride) rows
    have later (h : o ∈ rest) : Borrowed state query table count a n := by
      rcases List.mem_append.mp h with back | nextSeen
      · simp [retryTrace] at back
        rcases back with rfl | rfl | rfl <;> simp [event] at data
      · change o ∈ scanTrace base state key (table + index * stride + stride) rows at nextSeen
        rw [step] at nextSeen
        exact ih (index+1) next nextSeen
    have head (h : o ∈ [event base 7]) : Borrowed state query table count a n := by
      simp at h
      subst o
      simp [event] at data
    have checked (openPhase samePeer high family : Bool)
        (h : o ∈ checkedTrace base (state + BitVec.ofNat 64 cursor) openPhase samePeer high family) :=
      checkedData (query := query) ⟨index,indexBound⟩ openPhase samePeer high family h data
    rcases List.mem_append.mp seen with first | tail
    · exact head first
    · exact (List.mem_append.mp tail).elim (checked _ _ _ _) later


theorem publicAccess {base state query output : Address} {table : Nat} {key : Key} {rows : List Entry}
    {o : Observation} (seen : o ∈ publicTrace base state query output key table rows)
    {a : Address} {n : Nat} (data : o.data = some (a,n)) :
    Borrowed state query table rows.length a n ∨ (a = output ∧ n = 8) := by
  unfold publicTrace at seen
  rcases List.mem_append.mp seen with earlier | final
  · rcases List.mem_append.mp earlier with setup | loop
    · simp [setupTrace] at setup
      rcases setup with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [event] at data
      · obtain ⟨rfl,rfl⟩ := data; exact .inl .offset
      · obtain ⟨rfl,rfl⟩ := data; exact .inl .count
      · obtain ⟨rfl,rfl⟩ := data; exact .inl .key
      · obtain ⟨rfl,rfl⟩ := data; exact .inl .high
      · obtain ⟨rfl,rfl⟩ := data; exact .inl .family
    · apply Or.inl
      exact scanData rows 0 (Nat.zero_add _) (by simpa using loop) data
  · simp [exitTrace] at final
    rcases final with rfl | rfl | rfl <;> simp [event] at data
    obtain ⟨rfl,rfl⟩ := data
    exact .inr ⟨rfl,rfl⟩

end Libp2p.IpCount.RISCV64

noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Discv5.Baseline
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}



theorem countSafe (e : Boundary c p s) : Safe c (countEvents c) := by
  intro o mem a n data
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  rcases IpCount.RISCV64.publicAccess hx (a:=a) (n:=n) data with h | ⟨rfl,rfl⟩
  · exact .inl (.inr (countRead e h))
  · exact .inl (.inl ⟨rfl,c.localAt 120 (by decide) (by decide)⟩)

end Libp2p.PeerScore.RISCV64
