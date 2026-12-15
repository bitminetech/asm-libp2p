import Requirements.SeenFindX86_64Equal
import Proofs.SeenFindX86_64Finish

namespace Libp2p.SeenFind.X86_64
open X86 hiding Region
open IdxFind (Request DataAt cell record proposal SameLayout)
open IdxFind.X86_64 (Rights Preserved)
open VarintPut.X86_64 (Region Observation Within)

set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false

theorem safe {r : Rights} {b : Val} {s : Cpu} {q : Request} (e : Boundary r b s q) : Safe b s q := by
  have stack (n : Nat) (h : n ≤ 24) (j : Nat) (hj : j < 8) :
      Writable s (frame s + BitVec.ofNat 64 n + BitVec.ofNat 64 j) :=
    .inl ⟨n+j,by omega,by rw [BitVec.ofNat_add,BitVec.add_assoc]⟩
  have head (n : Nat) (h : n ≤ 40) (j : Nat) (hj : j < 8) :
      Readable s q (s.regs.rsi + BitVec.ofNat 64 n + BitVec.ofNat 64 j) :=
    .inr (.inr (.inl ⟨n+j,by omega,by rw [BitVec.ofNat_add,BitVec.add_assoc]⟩))
  intro o ho
  simp only [events,List.mem_append] at ho
  rcases ho with (pre|body)|post
  · simp [before] at pre
    rcases pre with rfl|rfl|rfl|rfl <;> simp [Within]
    · exact stack 8 (by decide)
    · exact stack 16 (by decide)
    · exact fun i hi => .inl ⟨i,by omega,rfl⟩
  · have mem : IdxFind.X86_64.MemoryClaim := IdxFind.X86_64.equal.memorySafety
    obtain ⟨_,_,_,inside⟩ := mem _ _ _ _ (nested e)
    obtain ⟨read,write⟩ := inside o body
    constructor
    · intro p n h i hi
      rcases read p n h i hi with state|query|⟨j,hj,eq⟩
      · exact .inr (.inr (.inr state))
      · exact .inr (.inr (.inl query))
      · exact .inl (.inl ⟨j,by omega,eq⟩)
    · exact fun p n h i hi => .inr (write p n h i hi)
  · simp [afterCall] at post
    rcases post with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Within]
    · exact fun i hi => .inl (stack 8 (by decide) i hi)
    · exact fun i hi => .inl (stack 16 (by decide) i hi)
    · exact fun i hi => .inl (.inr ⟨i,hi,rfl⟩)
    · exact head 24 (by decide)
    · exact head 16 (by decide)
    · exact fun i hi => .inr ⟨i,hi,rfl⟩
    · exact fun i hi => .inr (.inl ⟨i,hi,rfl⟩)

end Libp2p.SeenFind.X86_64
