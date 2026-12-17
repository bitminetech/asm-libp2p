import Proofs.CtlExtensionsRISCV64ExitZero
import Proofs.CtlExtensionsRISCV64Absent
import Proofs.CtlExtensionsRISCV64Skip
import Proofs.CtlExtensionsRISCV64Remember
import Proofs.CtlExtensionsRISCV64Penalty
import Requirements.CtlExtensionsRISCV64Equal
import Proofs.CtlExtensionsRISCV64NoInput
import Proofs.CtlExtensionsRISCV64Enter
import Proofs.CtlExtensionsRISCV64Short
import Proofs.CtlExtensionsRISCV64Advance
import Proofs.CtlExtensionsRISCV64Terminal
import Proofs.CtlExtensionsRISCV64Tenth
import Proofs.CtlExtensionsRISCV64Overflow
import Proofs.CtlExtensionsRISCV64Zero
import Proofs.CtlExtensionsRISCV64WireZero
import Proofs.CtlExtensionsRISCV64WireBytes
import Proofs.CtlExtensionsRISCV64WideShort
import Proofs.CtlExtensionsRISCV64Wide
import Proofs.CtlExtensionsRISCV64NarrowShort
import Proofs.CtlExtensionsRISCV64Narrow
import Proofs.CtlExtensionsRISCV64Unknown
import Proofs.CtlExtensionsRISCV64FixedMore
import Proofs.CtlExtensionsRISCV64FixedLast
import Proofs.CtlExtensionsRISCV64Integer
import Proofs.CtlExtensionsRISCV64Oversize
import Proofs.CtlExtensionsRISCV64Slice
import Proofs.CtlExtensionsRISCV64Start
import Proofs.CtlExtensionsRISCV64Exit
import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.CtlExtensionsRISCV64Invariant
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.CtlExtensions.RISCV64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30 reg31 put31)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {prev : Word} {c : Call} {p : Mapping} {s t u : Machine}

variable {prev : Word} {i j : Fin 95}


theorem executeStep {j k : Nat} {l : Label} {f g : Stage} (e : Boundary c p s)
    (h : Fits c.q j) (inv : Inv prev c p s t j f) (step : Step c.q j f l k g) :
    ∃ u, Segment c.base c.caller t (blockTrace c l) u ∧ Inv prev c p s u k g := by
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
    (h : Fits c.q j) (inv : Inv prev c p s t j f) (path : Path c.q j f xs k g) :
    ∃ u, Segment c.base c.caller t (xs.flatMap (blockTrace c)) u ∧ Inv prev c p s u k g ∧ Fits c.q k := by
  induction path generalizing t with
  | stop => exact ⟨t,.done _,inv,h⟩
  | next step _ ih =>
    obtain ⟨v,one,next⟩ := executeStep e h inv step
    obtain ⟨w,tail,fin,fit⟩ := ih (step.fits h) next
    exact ⟨w,one.append tail,fin,fit⟩

theorem executeSelection {o : Response} {d : Decision} {v : Option Word} {n : Nat}
    (e : Boundary c p s) (inv : Inv prev c p s t n (.report o)) (sel : Selection o prev d v) :
    ∃ u, Segment c.base c.caller t (decisionTrace c d) u ∧ After c p s u o prev v := by
  cases sel with
  | absent d0 =>
    exact simAbsent e inv d0
  | skip d0 d1 => exact simSkip e inv d0 d1
  | remember d0 d1 => exact simRemember e inv d0 d1

theorem executeSearch {n : Nat} {f : Stage} {xs : List Round} {v : Word}
    (e : Boundary c p s) (h : Fits c.q n) (inv : Inv prev c p s t n f) (search : Search c.q n f prev xs v) :
    ∃ u, Segment c.base c.caller t (xs.flatMap (roundTrace c)) u ∧ EndReady c p s u v := by
  induction search generalizing t with
  | done path _ select =>
    obtain ⟨u,dec,report,_⟩ := executePath e h inv path
    obtain ⟨w,sel,ready⟩ := executeSelection e report select
    refine ⟨w,?_,ready⟩
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,roundTrace]
    exact dec.append sel
  | more path _ select valid _ ih =>
    obtain ⟨u,dec,report,_⟩ := executePath e h inv path
    obtain ⟨w,sel,next⟩ := executeSelection e report select
    obtain ⟨z,rest,ready⟩ := ih valid next
    exact ⟨z,(dec.append sel).append rest,ready⟩

theorem executeScan {xs : List Round} (fresh : ¬repeated c.q) (e : Boundary c p s) (sch : Schedule c.q xs) :
    ∃ t, ScanRun c p s t ∧ Segment c.base c.caller s (events c xs) t ∧
      Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x10 = some 0#64 ∧
      t.mem = (result c p s).mem ∧ Footprint c p s t := by
  obtain ⟨a,first,inv⟩ := beginCheck e fresh
  have h : Fits c.q 0 := Nat.zero_le _
  obtain ⟨b,middle,final⟩ := executeSearch e h inv sch.1
  have tail : ∃ u, Segment c.base c.caller b (endPath c (lastValue c.q)) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧
      u.mem = (storeWord p s (c.actions+16) (marked c.q (lastValue c.q))).mem := by
    by_cases h : lastValue c.q = 0
    · exact finishExitZero e final h
    exact finishExit e final h
  obtain ⟨u,last,kept,pc,zero,mem⟩ := tail
  have run := (first.append middle).append last
  refine ⟨u,⟨xs,sch,run,pc⟩,run,kept,pc,zero,?_,?_⟩
  · unfold result reference;rw [if_neg fresh];exact mem
  have d0 := Delta.refl p c.owned s
  have ok : c.writable (c.actions+16) := rfl
  exact (Delta.word e d0 ok (wordOwned e ok) (marked c.q (lastValue c.q))).same mem

end Libp2p.CtlExtensions.RISCV64
