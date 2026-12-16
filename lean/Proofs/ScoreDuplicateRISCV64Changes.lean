import Proofs.ScoreDuplicateRISCV64Stack
noncomputable section
namespace Libp2p.ScoreDuplicate.RISCV64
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


theorem ok0 (c : Call) : c.writable (c.frame) := (.inl (.inl rfl) : c.writable (c.frame))
theorem ok16 (c : Call) : c.writable (c.frame+16) := (.inl (.inr (.inl rfl)) : c.writable (c.frame+16))
theorem ok24 (c : Call) : c.writable (c.frame+24) := (.inl (.inr (.inr (.inl rfl))) : c.writable (c.frame+24))
theorem ok32 (c : Call) : c.writable (c.frame+32) := (.inl (.inr (.inr (.inr (.inl rfl)))) : c.writable (c.frame+32))
theorem ok40 (c : Call) : c.writable (c.frame+40) := (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40))
theorem ok48 (c : Call) : c.writable (c.frame+48) := (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48))
theorem ok56 (c : Call) : c.writable (c.frame+56) := (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) : c.writable (c.frame+56))
theorem ok64 (c : Call) : c.writable (c.frame+64) := (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) : c.writable (c.frame+64))
theorem ok72 (c : Call) : c.writable (c.frame+72) := (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (rfl))))))))) : c.writable (c.frame+72))

theorem indexedRest (e : Boundary c p s) : Delta p c.rest (spills c p s) (indexed c p s) := by
  apply Delta.set e _ (ok40 c) (fun _ a => .inl (tailPart (i:=40) (by decide) (by decide) a))
  exact Delta.refl _ _ _

theorem locatedRest (e : Boundary c p s) : Delta p c.rest (spills c p s) (located c p s) := by
  apply Delta.set e _ (ok48 c) (fun _ a => .inl (tailPart (i:=48) (by decide) (by decide) a))
  apply Delta.set e _ (ok40 c) (fun _ a => .inl (tailPart (i:=40) (by decide) (by decide) a))
  exact Delta.refl _ _ _

theorem bufferedRest (v : Word) (e : Boundary c p s) : Delta p c.rest (spills c p s) (buffered v c p s) := by
  apply Delta.set e _ (ok56 c) (fun _ a => .inl (tailPart (i:=56) (by decide) (by decide) a))
  apply Delta.set e _ (ok48 c) (fun _ a => .inl (tailPart (i:=48) (by decide) (by decide) a))
  apply Delta.set e _ (ok40 c) (fun _ a => .inl (tailPart (i:=40) (by decide) (by decide) a))
  exact Delta.refl _ _ _

end Libp2p.ScoreDuplicate.RISCV64
