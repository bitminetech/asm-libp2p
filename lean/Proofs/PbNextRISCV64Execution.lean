import Requirements.PbNextRISCV64Equal
import Proofs.PbNextRISCV64NoInput
import Proofs.PbNextRISCV64Enter
import Proofs.PbNextRISCV64Short
import Proofs.PbNextRISCV64Advance
import Proofs.PbNextRISCV64Terminal
import Proofs.PbNextRISCV64Tenth
import Proofs.PbNextRISCV64Overflow
import Proofs.PbNextRISCV64Zero
import Proofs.PbNextRISCV64WireZero
import Proofs.PbNextRISCV64WireBytes
import Proofs.PbNextRISCV64WideShort
import Proofs.PbNextRISCV64Wide
import Proofs.PbNextRISCV64NarrowShort
import Proofs.PbNextRISCV64Narrow
import Proofs.PbNextRISCV64Unknown
import Proofs.PbNextRISCV64FixedMore
import Proofs.PbNextRISCV64FixedLast
import Proofs.PbNextRISCV64Integer
import Proofs.PbNextRISCV64Oversize
import Proofs.PbNextRISCV64Slice
import Proofs.PbNextRISCV64Start
import Proofs.PbNextRISCV64Exit
import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.PbNextRISCV64Invariant
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.PbNext.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30 reg31 put31)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {i j : Fin 85}


theorem executeStep {j k : Nat} {l : Label} {f g : Stage} (e : Boundary c p s)
    (h : Fits c.q j) (inv : Inv c p s t j f) (step : Step c.q j f l k g) :
    ∃ u, Segment c.base c.caller t (blockTrace c l) u ∧ Inv c p s u k g := by
  cases step with
  | noInput h0 => exact simNoInput e h inv h0
  | enter h0 => exact simEnter e h inv h0
  | short h0 => exact simShort e h inv h0
  | advance h0 h1 h2 h3 => exact simAdvance e h inv h0 h1 h2 h3
  | terminal h0 h1 h2 h3 => exact simTerminal e h inv h0 h1 h2 h3
  | tenth h0 h1 h2 => exact simTenth e h inv h0 h1 h2
  | overflow h0 h1 h2 => exact simOverflow e h inv h0 h1 h2
  | zero h0 => exact simZero e h inv h0
  | wireZero h0 h1 => exact simWireZero e h inv h0 h1
  | wireBytes h0 h1 h2 => exact simWireBytes e h inv h0 h1 h2
  | wideShort h0 h1 h2 h3 h4 => exact simWideShort e h inv h0 h1 h2 h3 h4
  | wide h0 h1 h2 h3 h4 => exact simWide e h inv h0 h1 h2 h3 h4
  | narrowShort h0 h1 h2 h3 h4 h5 => exact simNarrowShort e h inv h0 h1 h2 h3 h4 h5
  | narrow h0 h1 h2 h3 h4 h5 => exact simNarrow e h inv h0 h1 h2 h3 h4 h5
  | unknown h0 h1 h2 h3 h4 => exact simUnknown e h inv h0 h1 h2 h3 h4
  | fixedMore h0 h1 h2 h3 h4 => exact simFixedMore e h inv h0 h1 h2 h3 h4
  | fixedLast h0 h1 h2 h3 => exact simFixedLast e h inv h0 h1 h2 h3
  | integer h0 h1 => exact simInteger e h inv h0 h1
  | oversize h0 h1 h2 => exact simOversize e h inv h0 h1 h2
  | slice h0 h1 h2 => exact simSlice e h inv h0 h1 h2

theorem executePath {j k : Nat} {xs : List Label} {f g : Stage} (e : Boundary c p s)
    (h : Fits c.q j) (inv : Inv c p s t j f) (path : Path c.q j f xs k g) :
    ∃ u, Segment c.base c.caller t (xs.flatMap (blockTrace c)) u ∧ Inv c p s u k g ∧ Fits c.q k := by
  induction path generalizing t with
  | stop => exact ⟨t,.done _,inv,h⟩
  | next step _ ih =>
    obtain ⟨v,one,next⟩ := executeStep e h inv step
    obtain ⟨w,tail,fin,fit⟩ := ih (step.fits h) next
    exact ⟨w,one.append tail,fin,fit⟩

theorem execute {xs : List Label} (e : Boundary c p s) (sch : Schedule c.q xs) :
    ∃ t, Run c p s t ∧ Segment c.base c.caller s (events c xs) t ∧
      Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x10 = some 0#64 ∧
      t.mem = (result c p s).mem ∧ Footprint c p s t := by
  obtain ⟨a,first,inv⟩ := beginCheck e
  have h : Fits c.q 0 := Nat.zero_le _
  obtain ⟨_,path⟩ := sch.1
  obtain ⟨b,middle,final,_⟩ := executePath e h inv path
  obtain ⟨u,last,kept,pc,zero,mem⟩ := finishCheck e final
  have run := (first.append middle).append last
  refine ⟨u,⟨xs,sch,run,pc⟩,run,kept,pc,zero,mem,?_⟩
  have d0 := Delta.refl p c.owned s
  have ok0 : c.writable (c.actions) := (.inl rfl)
  have d1 := Delta.word e d0 ok0 (wordOwned e ok0) ((reference c.q).found)
  have ok1 : c.writable (c.actions+8) := (.inr (.inl rfl))
  have d2 := Delta.word e d1 ok1 (wordOwned e ok1) ((reference c.q).key >>> 3)
  have ok2 : c.writable (c.actions+16) := (.inr (.inr (.inl rfl)))
  have d3 := Delta.word e d2 ok2 (wordOwned e ok2) ((reference c.q).key &&& 7)
  have ok3 : c.writable (c.actions+24) := (.inr (.inr (.inr (.inl rfl))))
  have d4 := Delta.word e d3 ok3 (wordOwned e ok3) ((reference c.q).value)
  have ok4 : c.writable (c.actions+32) := (.inr (.inr (.inr (.inr (.inl rfl)))))
  have d5 := Delta.word e d4 ok4 (wordOwned e ok4) ((reference c.q).length)
  have ok5 : c.writable (c.actions+40) := (.inr (.inr (.inr (.inr (.inr rfl)))))
  have d6 := Delta.word e d5 ok5 (wordOwned e ok5) ((reference c.q).next)
  exact d6.same mem

end Libp2p.PbNext.RISCV64
