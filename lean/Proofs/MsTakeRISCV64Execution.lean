import Requirements.MsTakeRISCV64Equal
import Proofs.MsTakeRISCV64Empty
import Proofs.MsTakeRISCV64Full
import Proofs.MsTakeRISCV64Push
import Proofs.MsTakeRISCV64Short
import Proofs.MsTakeRISCV64Advance
import Proofs.MsTakeRISCV64Terminal
import Proofs.MsTakeRISCV64Tenth
import Proofs.MsTakeRISCV64Incomplete
import Proofs.MsTakeRISCV64Badtenth
import Proofs.MsTakeRISCV64Overflow
import Proofs.MsTakeRISCV64Zero
import Proofs.MsTakeRISCV64Toolong
import Proofs.MsTakeRISCV64Waitmore
import Proofs.MsTakeRISCV64Newline
import Proofs.MsTakeRISCV64Wrongend
import Proofs.MsTakeRISCV64Start
import Proofs.MsTakeRISCV64Exit
import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.MsTakeRISCV64Invariant
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.MsTake.RISCV64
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

variable {i j : Fin 56}


theorem executeStep {j k : Nat} {l : Label} {f g : Stage} (e : Boundary c p s)
    (h : Fits c.q j) (inv : Inv c p s t j f) (step : Step c.q j f l k g) :
    ∃ u, Segment c.base c.caller t (blockTrace c l) u ∧ Inv c p s u k g := by
  cases step with
  | empty h0 => exact simEmpty e h inv h0
  | full h0 h1 => exact simFull e h inv h0 h1
  | push h0 h1 => exact simPush e h inv h0 h1
  | short h0 h1 => exact simShort e h inv h0 h1
  | advance h0 h1 h2 h3 => exact simAdvance e h inv h0 h1 h2 h3
  | terminal h0 h1 h2 h3 => exact simTerminal e h inv h0 h1 h2 h3
  | tenth h0 h1 => exact simTenth e h inv h0 h1
  | incomplete h0 h1 => exact simIncomplete e h inv h0 h1
  | badTenth h0 h1 h2 => exact simBadtenth e h inv h0 h1 h2
  | overflow h0 h1 => exact simOverflow e h inv h0 h1
  | zero => exact simZero e h inv
  | tooLong h0 h1 => exact simToolong e h inv h0 h1
  | waitMore h0 h1 h2 => exact simWaitmore e h inv h0 h1 h2
  | newline h0 h1 h2 h3 h4 => exact simNewline e h inv h0 h1 h2 h3 h4
  | wrongEnd h0 h1 h2 h3 h4 => exact simWrongend e h inv h0 h1 h2 h3 h4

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
  have h : Fits c.q 0 := by simpa [Fits,size] using e.valid.held
  obtain ⟨b,middle,final,fit⟩ := executePath e h inv sch.1
  obtain ⟨u,last,kept,pc,zero,mem⟩ := finishCheck e final
  have run := (first.append middle).append last
  refine ⟨u,⟨xs,sch,run,pc⟩,run,kept,pc,zero,mem,?_⟩
  have d := dataDelta e fit
  have fin : Delta p c.owned s (finish (storeWord p) (data c p s (reference c.q).taken)
      c.state (reference c.q).width) := by
    cases (reference c.q).width with
    | none => exact d
    | some k =>
      have ok : c.writable (c.state+16) := .inr (.inl rfl)
      exact Delta.word e d ok (wordOwned e ok) (word k)
  have ok : c.writable (c.actions+24) := .inr (.inr (.inl rfl))
  have ok' : c.writable (c.actions+32) := .inr (.inr (.inr rfl))
  have d1 := Delta.word e fin ok (wordOwned e ok) (word (reference c.q).taken)
  have d2 := Delta.word e d1 ok' (wordOwned e ok') (reference c.q).outcome.code
  exact d2.same mem

end Libp2p.MsTake.RISCV64
