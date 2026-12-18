import Proofs.OnPartialSendRISCV64Stack
noncomputable section
namespace Libp2p.OnPartialSend.RISCV64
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

theorem indexedTail (e : Boundary c p s) : Delta p c.tail (spills c p s) (indexed c p s) := by
  apply Delta.set e _ (ok40 c) (fun _ a => tailPart (i:=40) (by decide) (by decide) a)
  exact Delta.refl _ _ _

theorem cacheTail (e : Boundary c p s) : Delta p c.tail (spills c p s) (cached c p s) := by
  apply Delta.set e _ (ok56 c) (fun _ a => tailPart (i:=56) (by decide) (by decide) a)
  exact indexedTail e

theorem locatedTail (e : Boundary c p s) : Delta p c.tail (spills c p s) (located c p s) := by
  apply Delta.set e _ (ok48 c) (fun _ a => tailPart (i:=48) (by decide) (by decide) a)
  exact cacheTail e

theorem readyTail (e : Boundary c p s) : Delta p c.tail (spills c p s) (ready c p s) := by
  unfold ready; split
  · exact cacheTail e
  · exact locatedTail e

theorem rest (h : Delta p c.tail (spills c p s) t) : Delta p c.rest (spills c p s) t :=
  h.widen (fun _ a => .inl a)

theorem localChange (e : Boundary c p s) (h : Delta p c.tail (spills c p s) t) :
    Delta p c.localMem.Contains s t := (spillChange e).chain h (fun _ a => tailLocal e a)

theorem submittedRest (e : Boundary c p s) : Delta p c.rest (spills c p s) (submitted c p s) := by
  apply Delta.word e (rest (readyTail e)) (a:=descriptor c.request c.q+40) (.inr rfl)
  intro i hi
  unfold descriptor offset
  split
  · exact .inr (.inr (.inr (by
      have h := region_contains_offset _ e.bufferValid (192+ i) (show 192+ i < 304 by omega)
      simpa [Call.buffers,address,word,BitVec.ofNat_add,← BitVec.add_assoc,show c.request+296#64+192#64 = c.request+448#64+40#64 by bv_omega] using h)))
  · exact .inr (.inr (.inr (by
      have h := region_contains_offset _ e.bufferValid (40+ i) (show 40+ i < 304 by omega)
      simpa [Call.buffers,address,word,BitVec.ofNat_add,← BitVec.add_assoc] using h)))

end Libp2p.OnPartialSend.RISCV64
