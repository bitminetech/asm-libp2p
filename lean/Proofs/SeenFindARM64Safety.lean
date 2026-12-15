import Requirements.SeenFindARM64Equal
import Proofs.SeenFindARM64Finish

namespace Libp2p.SeenFind.ARM64
open Arm64
open IdxFind (Request DataAt cell record proposal SameLayout Word)
open IdxFind.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)

set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false

theorem safe {b : Word} {s : State} {q : Request} (e : CallBoundary b s q) : Safe b s q := by
  have word (p : Word) (j : Fin 8) : Contains p 8 (p + BitVec.ofNat 64 j.val) := ⟨j,rfl⟩
  have stack (n : Nat) (h : n ≤ 24) (j : Fin 8) :
      Contains (frame s) 32 (frame s + BitVec.ofNat 64 n + BitVec.ofNat 64 j.val) :=
    subrange n (by omega) (word _ j)
  have head (n : Nat) (h : n ≤ 40) (j : Fin 8) :
      Contains (s.readReg64 .x1) 80 (s.readReg64 .x1 + BitVec.ofNat 64 n + BitVec.ofNat 64 j.val) :=
    subrange n (by omega) (word _ j)
  have base (j : Fin 8) : Contains (frame s) 32 (frame s + BitVec.ofNat 64 j.val) :=
    ⟨⟨j.val,by omega⟩,rfl⟩
  intro o ho p n
  simp only [events,List.mem_append] at ho
  rcases ho with (pre|body)|post
  · simp only [before,List.mem_cons,List.not_mem_nil,or_false] at pre
    rcases pre with rfl|rfl|rfl|rfl <;> simp
    all_goals rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) j
    · exact .inl (base j)
    · exact .inl (stack 8 (by decide) j)
    · exact .inl (stack 16 (by decide) j)
    · exact .inl (stack 24 (by decide) j)
  · have mem : IdxFind.ARM64.MemoryClaim := IdxFind.ARM64.equal.memorySafety
    obtain ⟨_,_,_,_,inside⟩ := mem _ _ _ (nested e)
    constructor
    · intro read j
      rcases inside o body p n read j with job|query
      · exact .inr (.inr (.inr job))
      · exact .inr (.inr (.inl query))
    · intro write j
      simp only [IdxFind.ARM64.events,List.mem_append] at body
      rcases body with (header|loop)|exit
      · simp [IdxFind.ARM64.headerTrace] at header
        rcases header with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at write
      · unfold IdxFind.ARM64.loopTrace at loop
        rcases IdxFind.scan_mem e.valid.index loop with quiet|⟨_,_,row⟩|⟨_,_,_,_,_,pair⟩
        · simp at quiet
          rcases quiet with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at write
        · simp at row
          rcases row with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at write
        · simp at pair
          rcases pair with rfl|rfl|rfl|rfl|rfl|rfl <;> simp at write
      · simp [IdxFind.ARM64.exitTrace] at exit
        rcases exit with rfl|rfl|rfl <;> simp at write
        obtain ⟨rfl,rfl⟩ := write
        exact .inr (word _ j)
  · simp [afterCall] at post
    rcases post with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) j
      · exact .inl (stack 16 (by decide) j)
      · exact .inl (stack 24 (by decide) j)
    · rintro rfl rfl j; exact .inr (.inl (word _ j))
    · rintro rfl rfl j; exact .inr (.inr (.inl (head 16 (by decide) j)))
    · rintro rfl rfl j; exact .inr (.inr (.inl (head 24 (by decide) j)))
    · rintro rfl rfl j; exact .inr (word _ j)
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) j
      · exact .inl (base j)
      · exact .inl (stack 8 (by decide) j)

end Libp2p.SeenFind.ARM64
