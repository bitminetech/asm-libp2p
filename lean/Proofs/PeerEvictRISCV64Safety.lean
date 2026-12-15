import Proofs.PeerEvictRISCV64Finish

noncomputable section
namespace Libp2p.PeerEvict.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open ShellPollSet.RISCV64 (patchWord_outside)

theorem footprint (e : Boundary c p s) (h : Resume c p s t) : Footprint c p s t := by
  intro a stack out slot
  have frame (j : Nat) (hj : j < 8) : a ≠ p.physical c.frameBase + BitVec.ofNat 64 j := by
    rw [← e.contiguous _ (.inl rfl) j hj]
    exact stack j (by omega)
  have dst (j : Nat) (hj : j < 8) : a ≠ p.physical c.output + BitVec.ofNat 64 j := by
    rw [← e.contiguous _ (.inr rfl) j hj]
    exact out j hj
  rw [h.delta a slot,marked,patchWord_outside _ _ _ _ dst,spills,patchWord_outside _ _ _ _ frame]

theorem safe (e : Boundary c p s) (h : Resume c p s t) : Safe c := by
  have data (k : Nat) (lt : k < c.q.count) (off n : Nat) (hn : off+n ≤ 184) :
      Span (c.record k) (peer c.peers k + BitVec.ofNat 64 off) n := by
    intro j hj
    rw [address_offset]
    exact region_contains_offset _ (e.recordValid k lt) _ (by change off+j < 184; omega)
  have loop (n : Nat) (le : n ≤ c.q.count) : ∀ o ∈ scan c n, Allowed c o := by
    induction n with
    | zero => simp [scan]
    | succ n ih =>
      intro o ho
      rcases List.mem_append.mp ho with hv|hv
      · intro a len eq
        simp only [visit,List.mem_append] at hv
        rcases hv with main|more
        · simp at main
          rcases main with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at eq
          obtain ⟨rfl,rfl⟩ := eq
          exact .inr (.inr (.inr ⟨n,le,.inl (data n le 4 4 (by decide))⟩))
        split at more
        · rcases List.mem_append.mp more with first|second
          · simp at first
            rcases first with rfl|rfl <;> simp [event] at eq
            obtain ⟨rfl,rfl⟩ := eq
            exact .inr (.inr (.inr ⟨n,le,.inl (data n le 152 8 (by decide))⟩))
          split at second
          · simp at second
            rcases second with rfl|rfl|rfl <;> simp [event] at eq
          · cases second
        · cases more
      · exact ih (by omega) o hv
  intro o ho
  simp only [events,before,List.mem_append] at ho
  rcases ho with (((pre|scanMem)|last)|mid)|post
  · intro a n eq
    simp [initial] at pre
    rcases pre with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at eq
    all_goals obtain ⟨rfl,rfl⟩ := eq
    · exact .inl (e.frameSpan rfl)
    · right; right; left
      intro j hj
      change c.arg.Contains (c.shape + BitVec.ofNat 64 8 + BitVec.ofNat 64 j)
      rw [address_offset]
      exact region_contains_offset _ e.argValid _ (by change 8+j < 16; omega)
  · exact loop _ (Nat.le_refl _) o scanMem
  · intro a n eq
    rcases List.mem_append.mp last with pre|more
    · simp at pre
      rcases pre with rfl|rfl|rfl <;> simp [event] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact .inr (.inl (fun j hj => region_contains_offset _ e.outValid j hj))
    split at more
    · cases more
    · simp at more
      rcases more with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact .inr (.inr (.inl (fun j hj => region_contains_offset _ e.argValid j (by change j < 16; omega))))
  · exact h.safe o mid
  · intro a n eq
    simp [afterCall] at post
    rcases post with rfl|rfl|rfl|rfl <;> simp [event] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact .inl (e.frameSpan rfl)

theorem bound (h : Resume c p s t) :
    (events c).length ≤ 13*c.q.count + 6*c.q.row.count + 32 := by
  have visits (n : Nat) : (scan c n).length ≤ 13*n := by
    induction n with
    | zero => simp [scan]
    | succ n ih =>
      have v : (visit c n).length ≤ 13 := by
        unfold visit
        split <;> simp
        split <;> simp
      rw [scan,List.length_append]
      omega
  have v := visits c.q.count
  have mid := h.bound
  cases hit : selected c.q <;> simp [events,before,initial,dispatch,hit,afterCall] <;> omega

end Libp2p.PeerEvict.RISCV64
