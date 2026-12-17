import Proofs.MsTakeARM64Empty
import Proofs.MsTakeARM64Full
import Proofs.MsTakeARM64Push
import Proofs.MsTakeARM64Short
import Proofs.MsTakeARM64Advance
import Proofs.MsTakeARM64Terminal
import Proofs.MsTakeARM64Tenth
import Proofs.MsTakeARM64Incomplete
import Proofs.MsTakeARM64Badtenth
import Proofs.MsTakeARM64Overflow
import Proofs.MsTakeARM64Zero
import Proofs.MsTakeARM64Toolong
import Proofs.MsTakeARM64Waitmore
import Proofs.MsTakeARM64Newline
import Proofs.MsTakeARM64Wrongend
import Proofs.MsTakeARM64Start
import Proofs.MsTakeARM64Exit
import Proofs.MsTakeARM64Invariant
namespace Libp2p.MsTake.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem executeCheck {j : Nat} {l : Label} {f : Stage}
    (c : Check b s t q l j f) :
    ∃ u, Segment b t (blockTrace b s q l) u ∧ Inv b s u q j f := by
  obtain ⟨loc,tr,inv⟩ := c
  have run := loc.run
  rw [tr] at run
  exact ⟨_,run,inv⟩

theorem executeStep {j k : Nat} {l : Label} {f g : Stage} (e : CallBoundary b s q)
    (h : Fits q j) (inv : Inv b s t q j f) (step : Step q j f l k g) :
    ∃ u, Segment b t (blockTrace b s q l) u ∧ Inv b s u q k g := by
  cases step with
  | empty h0 => exact executeCheck (simEmpty e h inv h0)
  | full h0 h1 => exact executeCheck (simFull e h inv h0 h1)
  | push h0 h1 => exact executeCheck (simPush e h inv h0 h1)
  | short h0 h1 => exact executeCheck (simShort e h inv h0 h1)
  | advance h0 h1 h2 h3 => exact executeCheck (simAdvance e h inv h0 h1 h2 h3)
  | terminal h0 h1 h2 h3 => exact executeCheck (simTerminal e h inv h0 h1 h2 h3)
  | tenth h0 h1 => exact executeCheck (simTenth e h inv h0 h1)
  | incomplete h0 h1 => exact executeCheck (simIncomplete e h inv h0 h1)
  | badTenth h0 h1 h2 => exact executeCheck (simBadtenth e h inv h0 h1 h2)
  | overflow h0 h1 => exact executeCheck (simOverflow e h inv h0 h1)
  | zero => exact executeCheck (simZero e h inv)
  | tooLong h0 h1 => exact executeCheck (simToolong e h inv h0 h1)
  | waitMore h0 h1 h2 => exact executeCheck (simWaitmore e h inv h0 h1 h2)
  | newline h0 h1 h2 h3 h4 => exact executeCheck (simNewline e h inv h0 h1 h2 h3 h4)
  | wrongEnd h0 h1 h2 h3 h4 => exact executeCheck (simWrongend e h inv h0 h1 h2 h3 h4)

theorem executePath {j k : Nat} {xs : List Label} {f g : Stage} (e : CallBoundary b s q)
    (h : Fits q j) (inv : Inv b s t q j f) (p : Path q j f xs k g) :
    ∃ u, Segment b t (xs.flatMap (blockTrace b s q)) u ∧ Inv b s u q k g ∧ Fits q k := by
  induction p generalizing t with
  | stop => exact ⟨t,.stop _,inv,h⟩
  | next step _ ih =>
    obtain ⟨u,one,next⟩ := executeStep e h inv step
    obtain ⟨v,tail,fin,fit⟩ := ih (step.fits h) next
    exact ⟨v,one.append tail,fin,fit⟩

theorem execute {xs : List Label} (e : CallBoundary b s q) (sch : Schedule q xs) :
    ∃ t, Run b s t q ∧ Segment b s (events b s q xs) t ∧ Preserved s t ∧
      ptr t = 0 ∧ t.mem = result s q ∧ Footprint s t q := by
  obtain ⟨loc,tr,inv⟩ := beginCheck e
  have start := loc.run
  rw [tr] at start
  have h : Fits q 0 := by simpa [Fits,size] using e.valid.held
  obtain ⟨u,middle,report,fit⟩ := executePath e h inv sch.1
  obtain ⟨⟨loc',tr',zero,mem,abi⟩,st⟩ := finishCheck e fit report
  have last := loc'.run
  rw [tr'] at last
  have run := (start.append middle).append last
  refine ⟨_,⟨xs,sch,run,abi.1⟩,run,abi,zero,mem,?_⟩
  unfold Footprint
  rw [mem]
  exact ⟨st.1,st.2.2.2⟩

end Libp2p.MsTake.ARM64
