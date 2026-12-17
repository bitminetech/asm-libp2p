import Proofs.CtlExtensionsX86_64Absent
import Proofs.CtlExtensionsX86_64Skip
import Proofs.CtlExtensionsX86_64Remember
import Proofs.CtlExtensionsX86_64Penalty
import Proofs.CtlExtensionsX86_64NoInput
import Proofs.CtlExtensionsX86_64Enter
import Proofs.CtlExtensionsX86_64Short
import Proofs.CtlExtensionsX86_64Advance
import Proofs.CtlExtensionsX86_64Terminal
import Proofs.CtlExtensionsX86_64Tenth
import Proofs.CtlExtensionsX86_64Overflow
import Proofs.CtlExtensionsX86_64Zero
import Proofs.CtlExtensionsX86_64WireZero
import Proofs.CtlExtensionsX86_64WireBytes
import Proofs.CtlExtensionsX86_64WideShort
import Proofs.CtlExtensionsX86_64Wide
import Proofs.CtlExtensionsX86_64NarrowShort
import Proofs.CtlExtensionsX86_64Narrow
import Proofs.CtlExtensionsX86_64Unknown
import Proofs.CtlExtensionsX86_64FixedMore
import Proofs.CtlExtensionsX86_64FixedLast
import Proofs.CtlExtensionsX86_64Integer
import Proofs.CtlExtensionsX86_64Oversize
import Proofs.CtlExtensionsX86_64Slice
import Proofs.CtlExtensionsX86_64Start
import Proofs.CtlExtensionsX86_64Exit
import Proofs.CtlExtensionsX86_64Invariant
namespace Libp2p.CtlExtensions.X86_64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

variable {prev : Word} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem executeCheck {j : Nat} {l : Label} {f : Stage}
    (e : Boundary r b s q) (c : Check prev r b s t q l j f) :
    ∃ u, Segment r b t (blockTrace b s q l) u ∧ Inv prev b s u q j f := by
  obtain ⟨loc,tr,pr,inv⟩ := c
  have run := loc.run e.code (by rw [tr];exact pr)
  rw [tr] at run
  exact ⟨_,run,inv⟩

theorem executeStep {j k : Nat} {l : Label} {f g : Stage} (e : Boundary r b s q)
    (h : Fits q j) (inv : Inv prev b s t q j f) (step : Step q j f l k g) :
    ∃ u, Segment r b t (blockTrace b s q l) u ∧ Inv prev b s u q k g := by
  cases step with
  | noInput h0 => exact executeCheck e (simNoInput e h inv h0)
  | enter h0 => exact executeCheck e (simEnter e h inv h0)
  | short h0 => exact executeCheck e (simShort e h inv h0)
  | advance h0 h1 h2 h3 => exact simAdvance e h inv h0 h1 h2 h3
  | terminal h0 h1 h2 h3 => exact executeCheck e (simTerminal e h inv h0 h1 h2 h3)
  | tenth h0 h1 h2 => exact executeCheck e (simTenth e h inv h0 h1 h2)
  | overflow h0 h1 h2 => exact executeCheck e (simOverflow e h inv h0 h1 h2)
  | zero h0 => exact executeCheck e (simZero e h inv h0)
  | wireZero h0 h1 => exact executeCheck e (simWireZero e h inv h0 h1)
  | wireBytes h0 h1 h2 => exact executeCheck e (simWireBytes e h inv h0 h1 h2)
  | wideShort h0 h1 h2 h3 h4 => exact executeCheck e (simWideShort e h inv h0 h1 h2 h3 h4)
  | wide h0 h1 h2 h3 h4 => exact executeCheck e (simWide e h inv h0 h1 h2 h3 h4)
  | narrowShort h0 h1 h2 h3 h4 h5 => exact executeCheck e (simNarrowShort e h inv h0 h1 h2 h3 h4 h5)
  | narrow h0 h1 h2 h3 h4 h5 => exact executeCheck e (simNarrow e h inv h0 h1 h2 h3 h4 h5)
  | unknown h0 h1 h2 h3 h4 => exact executeCheck e (simUnknown e h inv h0 h1 h2 h3 h4)
  | fixedMore h0 h1 h2 h3 h4 => exact executeCheck e (simFixedMore e h inv h0 h1 h2 h3 h4)
  | fixedLast h0 h1 h2 h3 => exact executeCheck e (simFixedLast e h inv h0 h1 h2 h3)
  | integer h0 h1 => exact executeCheck e (simInteger e h inv h0 h1)
  | oversize h0 h1 h2 => exact executeCheck e (simOversize e h inv h0 h1 h2)
  | slice h0 h1 h2 => exact executeCheck e (simSlice e h inv h0 h1 h2)

theorem executePath {j k : Nat} {xs : List Label} {f g : Stage} (e : Boundary r b s q)
    (h : Fits q j) (inv : Inv prev b s t q j f) (p : Path q j f xs k g) :
    ∃ u, Segment r b t (xs.flatMap (blockTrace b s q)) u ∧ Inv prev b s u q k g ∧ Fits q k := by
  induction p generalizing t with
  | stop => exact ⟨t,.stop _,inv,h⟩
  | next step _ ih =>
    obtain ⟨u,one,next⟩ := executeStep e h inv step
    obtain ⟨v,tail,fin,fit⟩ := ih (step.fits h) next
    exact ⟨v,one.append tail,fin,fit⟩

theorem executeSelection {o : Response} {d : Decision} {v : Option Word} {n : Nat}
    (e : Boundary r b s q) (inv : Inv prev b s t q n (.report o)) (sel : Selection o prev d v) :
    ∃ u, Segment r b t ((decidePath d).map (event b s q 0)) u ∧ After b s u q o prev v := by
  cases sel with
  | absent d0 =>
    obtain ⟨loc,tr,pr,next⟩ := simAbsent e inv d0
    have run := loc.run e.code (by rw [tr];exact pr)
    rw [tr] at run
    exact ⟨_,run,next⟩
  | skip d0 d1 => exact simSkip e inv d0 d1
  | remember d0 d1 => exact simRemember e inv d0 d1

theorem executeSearch {n : Nat} {f : Stage} {xs : List Round} {v : Word}
    (e : Boundary r b s q) (h : Fits q n) (inv : Inv prev b s t q n f) (p : Search q n f prev xs v) :
    ∃ u, Segment r b t (xs.flatMap (roundTrace b s q)) u ∧ EndReady b s u q v := by
  induction p generalizing t with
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

theorem executeScan {xs : List Round} (fresh : ¬repeated q) (e : Boundary r b s q) (sch : Schedule q xs) :
    ∃ t, ScanRun r b s t q ∧ Segment r b s (events b s q xs) t ∧ Preserved s t ∧
      t.regs.rax = 0 ∧ t.mem = result s q ∧ Footprint s t q := by
  obtain ⟨loc,tr,pr,inv⟩ := beginCheck e fresh
  have start := loc.run e.code (by rw [tr];exact pr)
  rw [tr] at start
  have h : Fits q 0 := Nat.zero_le _
  obtain ⟨u,middle,report⟩ := executeSearch e h inv sch.1
  obtain ⟨⟨loc',tr',pr',zero,mem,abi⟩,st⟩ := finishCheck fresh e report
  have last := loc'.run e.code (by rw [tr'];exact pr')
  rw [tr'] at last
  have run := (start.append middle).append last
  refine ⟨_,⟨xs,sch,run,abi.2.1⟩,run,abi,zero,mem,?_⟩
  unfold Footprint
  rw [mem]
  exact st

end Libp2p.CtlExtensions.X86_64
