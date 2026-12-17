import Proofs.MsTakeX86_64Empty
import Proofs.MsTakeX86_64Full
import Proofs.MsTakeX86_64Push
import Proofs.MsTakeX86_64Short
import Proofs.MsTakeX86_64Advance
import Proofs.MsTakeX86_64Terminal
import Proofs.MsTakeX86_64Tenth
import Proofs.MsTakeX86_64Incomplete
import Proofs.MsTakeX86_64Badtenth
import Proofs.MsTakeX86_64Overflow
import Proofs.MsTakeX86_64Zero
import Proofs.MsTakeX86_64Toolong
import Proofs.MsTakeX86_64Waitmore
import Proofs.MsTakeX86_64Newline
import Proofs.MsTakeX86_64Wrongend
import Proofs.MsTakeX86_64Start
import Proofs.MsTakeX86_64Exit
import Proofs.MsTakeX86_64Invariant
namespace Libp2p.MsTake.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem executeCheck {j : Nat} {l : Label} {f : Stage}
    (e : Boundary r b s q) (c : Check r b s t q l j f) :
    ∃ u, Segment r b t (blockTrace b s q l) u ∧ Inv b s u q j f := by
  obtain ⟨loc,tr,pr,inv⟩ := c
  have run := loc.run e.code (by rw [tr];exact pr)
  rw [tr] at run
  exact ⟨_,run,inv⟩

theorem executeStep {j k : Nat} {l : Label} {f g : Stage} (e : Boundary r b s q)
    (h : Fits q j) (inv : Inv b s t q j f) (step : Step q j f l k g) :
    ∃ u, Segment r b t (blockTrace b s q l) u ∧ Inv b s u q k g := by
  cases step with
  | empty h0 => exact executeCheck e (simEmpty e h inv h0)
  | full h0 h1 => exact executeCheck e (simFull e h inv h0 h1)
  | push h0 h1 => exact executeCheck e (simPush e h inv h0 h1)
  | short h0 h1 => exact executeCheck e (simShort e h inv h0 h1)
  | advance h0 h1 h2 h3 => exact simAdvance e h inv h0 h1 h2 h3
  | terminal h0 h1 h2 h3 => exact executeCheck e (simTerminal e h inv h0 h1 h2 h3)
  | tenth h0 h1 => exact executeCheck e (simTenth e h inv h0 h1)
  | incomplete h0 h1 => exact executeCheck e (simIncomplete e h inv h0 h1)
  | badTenth h0 h1 h2 => exact executeCheck e (simBadtenth e h inv h0 h1 h2)
  | overflow h0 h1 => exact executeCheck e (simOverflow e h inv h0 h1)
  | zero => exact executeCheck e (simZero e h inv)
  | tooLong h0 h1 => exact executeCheck e (simToolong e h inv h0 h1)
  | waitMore h0 h1 h2 => exact executeCheck e (simWaitmore e h inv h0 h1 h2)
  | newline h0 h1 h2 h3 h4 => exact executeCheck e (simNewline e h inv h0 h1 h2 h3 h4)
  | wrongEnd h0 h1 h2 h3 h4 => exact executeCheck e (simWrongend e h inv h0 h1 h2 h3 h4)

theorem executePath {j k : Nat} {xs : List Label} {f g : Stage} (e : Boundary r b s q)
    (h : Fits q j) (inv : Inv b s t q j f) (p : Path q j f xs k g) :
    ∃ u, Segment r b t (xs.flatMap (blockTrace b s q)) u ∧ Inv b s u q k g ∧ Fits q k := by
  induction p generalizing t with
  | stop => exact ⟨t,.stop _,inv,h⟩
  | next step _ ih =>
    obtain ⟨u,one,next⟩ := executeStep e h inv step
    obtain ⟨v,tail,fin,fit⟩ := ih (step.fits h) next
    exact ⟨v,one.append tail,fin,fit⟩

theorem execute {xs : List Label} (e : Boundary r b s q) (sch : Schedule q xs) :
    ∃ t, Run r b s t q ∧ Segment r b s (events b s q xs) t ∧ Preserved s t ∧
      t.regs.rax = 0 ∧ t.mem = result s q ∧ Footprint s t q := by
  obtain ⟨loc,tr,pr,inv⟩ := beginCheck e
  have start := loc.run e.code (by rw [tr];exact pr)
  rw [tr] at start
  have h : Fits q 0 := by simpa [Fits,size] using e.valid.held
  obtain ⟨u,middle,report,fit⟩ := executePath e h inv sch.1
  obtain ⟨⟨loc',tr',pr',zero,mem,abi⟩,st⟩ := finishCheck e fit report
  have last := loc'.run e.code (by rw [tr'];exact pr')
  rw [tr'] at last
  have run := (start.append middle).append last
  refine ⟨_,⟨xs,sch,run,abi.2.1⟩,run,abi,zero,mem,?_⟩
  unfold Footprint
  rw [mem]
  exact st

end Libp2p.MsTake.X86_64
