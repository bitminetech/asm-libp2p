import Requirements.PeerEvictARM64Equal
import Proofs.PeerEvictARM64Finish

namespace Libp2p.PeerEvict.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open SeenFind (subrange)
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false

theorem safe {b : Word} {s : State} {q : Request} (_e : CallBoundary b s q) : Safe b s q := by
  have low (p : Word) (j : Fin 8) : Contains p 16 (p + BitVec.ofNat 64 j.val) :=
    ⟨⟨j.val,by omega⟩,rfl⟩
  have high (p : Word) (j : Fin 8) : Contains p 16 (p+8 + BitVec.ofNat 64 j.val) :=
    subrange 8 (by decide : 8+8 ≤ 16) ⟨j,rfl⟩
  intro o ho p n
  simp only [events,before,List.mem_append] at ho
  rcases ho with (((pre|body)|finish)|inner)|post
  · simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at pre
    rcases pre with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) j
      · exact .inl (.inl (low _ j))
      · exact .inl (.inl (high _ j))
    · rintro rfl rfl j; exact .inr (.inl (high _ j))
  · have inside (k : Nat) (h : o ∈ scan b s q k) : ∃ i < k, o ∈ visit b s q i := by
      induction k with
      | zero => cases h
      | succ k ih =>
        rcases List.mem_append.mp h with a|a
        · exact ⟨k,by omega,a⟩
        obtain ⟨i,hi,t⟩ := ih a
        exact ⟨i,by omega,t⟩
    obtain ⟨i,lt,v⟩ := inside _ body
    simp only [visit,List.mem_append] at v
    rcases v with v|v
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at v
      rcases v with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
      rintro rfl rfl j
      exact .inr (.inr ⟨i,lt,subrange 4 (by decide : 4+4 ≤ 184) ⟨j,rfl⟩⟩)
    · split at v
      · rcases List.mem_append.mp v with v|v
        · simp at v
          rcases v with rfl|rfl|rfl <;> simp
          rintro rfl rfl j
          exact .inr (.inr ⟨i,lt,subrange 152 (by decide : 152+8 ≤ 184) ⟨j,rfl⟩⟩)
        · split at v
          · simp at v
            rcases v with rfl|rfl|rfl <;> simp
          · cases v
      · cases v
  · simp only [dispatch,List.mem_append] at finish
    rcases finish with v|v
    · simp at v
      rcases v with rfl|rfl|rfl <;> simp
      rintro rfl rfl j; exact .inl (.inr ⟨j,rfl⟩)
    · split at v
      · cases v
      · simp at v
        rcases v with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
        rintro rfl rfl j; exact .inr (.inl (low _ j))
  · cases hit : selected q with
    | none => simp [middle,hit] at inner
    | some i =>
      simp only [middle,hit,Option.map_some,Option.getD_some,leafTrace,List.mem_append] at inner
      rcases inner with header|loop
      · simp [PeerRelease.ARM64.headerTrace] at header
        rcases header with rfl|rfl|rfl <;> simp
        · rintro rfl rfl j; exact .inr (.inl (low _ j))
        · rintro rfl rfl j; exact .inr ⟨i,hit,.inl ⟨j,rfl⟩⟩
      · generalize hk : q.row.count = k at loop
        generalize ha : 0 = a at loop
        have len : a+k = q.row.count := by omega
        clear hk ha
        induction k generalizing a with
        | zero =>
          simp [PeerRelease.ARM64.loopTrace] at loop
          rcases loop with rfl|rfl|rfl|rfl <;> simp
        | succ k ih =>
          rcases List.mem_append.mp loop with v|v
          · simp at v
            rcases v with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
            rintro rfl rfl j
            refine .inr ⟨i,hit,.inr ⟨⟨a*8+j.val,by unfold PeerRelease.Request.span;omega⟩,?_⟩⟩
            simp [PeerRelease.cell,PeerRelease.displacement,BitVec.ofNat_add,BitVec.add_assoc]
          · exact ih (a+1) v (by omega)
  · simp [afterCall] at post
    rcases post with rfl|rfl|rfl <;> simp
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) j
    · exact .inl (low _ j)
    · exact .inl (high _ j)

theorem bound (b : Word) (s : State) (q : Request) :
    (events b s q).length ≤ 13*q.count + 6*q.row.count + 32 := by
  have visits (n : Nat) : (scan b s q n).length ≤ 13*n := by
    induction n with
    | zero => simp [scan]
    | succ n ih =>
      have v : (visit b s q n).length ≤ 13 := by
        unfold visit
        split <;> simp
        split <;> simp
      rw [scan,List.length_append]
      omega
  have leaf (base r : Word) (j k : Nat) :
      (PeerRelease.ARM64.loopTrace base r j k).length = 6*k+4 := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      rw [PeerRelease.ARM64.loopTrace,List.length_append,ih]
      simp; omega
  have v := visits q.count
  cases hit : selected q <;>
    simp [events,before,initial,middle,dispatch,hit,afterCall,leafTrace,PeerRelease.ARM64.headerTrace,leaf] <;> omega

end Libp2p.PeerEvict.ARM64
