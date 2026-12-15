import Requirements.SeenFindRISCV64Equal
import Proofs.SeenFindRISCV64Memory

noncomputable section
namespace Libp2p.SeenFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open IdxFind (Request DataAt SameLayout)
open IdxFind.RISCV64 (Borrowed OutByte)
open VarintLength.RISCV64 (patchWord)

set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false

open VarintLength.RISCV64 (region_contains_offset address_offset)

theorem safe {c : Call} {p : Mapping} {s u : Machine} (e : Boundary c p s)
    (cb : IdxFind.RISCV64.Boundary p u (leaf c.base) c.node c.input c.output (c.base+12) c.q) :
    Safe c := by
  have out : Span c.out c.output 8 := fun i hi => region_contains_offset _ e.outValid i hi
  have header (n : Nat) (h : n ≤ 40) : Span c.arg (c.input + BitVec.ofNat 64 n) 8 := by
    intro j hj
    rw [address_offset]
    exact region_contains_offset _ e.argValid _ (show n+j < 80 by omega)
  intro o ho a n data
  simp only [events,List.mem_append] at ho
  rcases ho with (pre|body)|post
  · simp [before] at pre
    rcases pre with rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
    all_goals obtain ⟨rfl,rfl⟩ := data
    · exact .inl (e.frameSpan (slot0 c))
    · exact .inl (e.frameSpan (slot8 c))
    · exact .inl (e.frameSpan (slot16 c))
  · have mem : IdxFind.RISCV64.MemoryClaim := IdxFind.RISCV64.equal.memorySafety
    obtain ⟨_,_,_,inside⟩ := mem _ _ _ _ _ _ _ _ cb
    rcases inside o body a n data with ⟨_,h⟩|⟨_,h⟩
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  · simp [afterCall] at post
    rcases post with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
    all_goals obtain ⟨rfl,rfl⟩ := data
    · exact .inl (e.frameSpan (slot8 c))
    · exact .inl (e.frameSpan (slot16 c))
    · exact .inr (.inl out)
    · exact .inr (.inr (.inr (header 24 (by decide))))
    · exact .inr (.inr (.inr (header 16 (by decide))))
    · exact .inr (.inl out)
    · exact .inl (e.frameSpan (slot0 c))

end Libp2p.SeenFind.RISCV64
