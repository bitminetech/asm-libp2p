import Proofs.PbNextX86_64NoInput
import Proofs.PbNextX86_64Enter
import Proofs.PbNextX86_64Short
import Proofs.PbNextX86_64Advance
import Proofs.PbNextX86_64Terminal
import Proofs.PbNextX86_64Tenth
import Proofs.PbNextX86_64Overflow
import Proofs.PbNextX86_64Zero
import Proofs.PbNextX86_64WireZero
import Proofs.PbNextX86_64WireBytes
import Proofs.PbNextX86_64WideShort
import Proofs.PbNextX86_64Wide
import Proofs.PbNextX86_64NarrowShort
import Proofs.PbNextX86_64Narrow
import Proofs.PbNextX86_64Unknown
import Proofs.PbNextX86_64FixedMore
import Proofs.PbNextX86_64FixedLast
import Proofs.PbNextX86_64Integer
import Proofs.PbNextX86_64Oversize
import Proofs.PbNextX86_64Slice
import Proofs.PbNextX86_64Start
import Proofs.PbNextX86_64Exit
import Proofs.PbNextX86_64Invariant
namespace Libp2p.PbNext.X86_64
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
  have h : Fits q 0 := Nat.zero_le _
  obtain ⟨_,path⟩ := sch.1
  obtain ⟨u,middle,report,_⟩ := executePath e h inv path
  obtain ⟨⟨loc',tr',pr',zero,mem,abi⟩,st⟩ := finishCheck e report
  have last := loc'.run e.code (by rw [tr'];exact pr')
  rw [tr'] at last
  have run := (start.append middle).append last
  refine ⟨_,⟨xs,sch,run,abi.2.1⟩,run,abi,zero,mem,?_⟩
  unfold Footprint
  rw [mem]
  exact st

end Libp2p.PbNext.X86_64
