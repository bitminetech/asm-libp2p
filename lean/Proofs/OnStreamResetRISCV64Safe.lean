import Proofs.OnStreamResetRISCV64Setup
noncomputable section
namespace Libp2p.OnStreamReset.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open OnStreamClose (inTable hit route header flags kind visible live matchesGeneration app slot record)
open Slot (low32 high32)

theorem safe (e : Boundary c p s) (run : Run c p s t) : Safe c := by
  have size := OnStreamClose.header_fits e.valid.table
  have rd (i : Nat) (a : i%8 = 0) (lim : i+8 ≤ c.q.row.extent) :
      c.readable (c.state+word i) 8 := ⟨rfl,.inr (.inr ⟨i,a,lim,rfl⟩)⟩
  have readA : c.readable (c.input+16) 8 := ⟨rfl,.inl rfl⟩
  have readF : c.readable c.frame 8 := ⟨rfl,.inr (.inl (.inl rfl))⟩
  have readS : c.readable c.slot 8 := ⟨rfl,.inr (.inl (.inr (.inl rfl)))⟩
  have readN := rd 1320 rfl (by omega)
  have readB := rd 1312 rfl (by omega)
  constructor
  · intro o ho a n h
    have row (inside : inTable c.q.row) : c.readable c.record 8 ∧
        c.readable (c.record+32) 8 ∧ c.readable (c.record+24) 8 := by
      exact ⟨by simpa [word,StreamReset.word,HeapFree.word] using (field e inside 0 rfl (by decide)).1,
        (field e inside 32 rfl (by decide)).1,(field e inside 24 rfl (by decide)).1⟩
    by_cases inside : inTable c.q.row
    · obtain ⟨hd,k,f⟩ := row inside
      simp only [entry,probe,route,resume,if_pos inside,List.append_nil] at ho
      repeat' split at ho
      all_goals simp [List.mem_cons] at ho
      all_goals rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at h
      all_goals obtain ⟨rfl,rfl⟩ := h
      all_goals first | exact readF | exact readA | exact readB | exact readN | exact hd | exact k | exact f
    simp [entry,probe,route,resume,inside] at ho
    rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at h
    all_goals obtain ⟨rfl,rfl⟩ := h
    all_goals first | exact readF | exact readA | exact readN
  intro hit
  obtain ⟨_,_,_,_,l⟩ := run
  rw [if_pos hit] at l
  obtain ⟨_,_,_,bd,child,_⟩ := l
  refine ⟨?_,StreamReset.RISCV64.safe bd child⟩
  intro o ho a n h
  simp [send] at ho
  rcases ho with rfl|rfl|rfl
  all_goals simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at h
  obtain ⟨rfl,rfl⟩ := h;exact readS

end Libp2p.OnStreamReset.RISCV64
