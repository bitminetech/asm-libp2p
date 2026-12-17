import Proofs.PbNextARM64NoInput
import Proofs.PbNextARM64Enter
import Proofs.PbNextARM64Short
import Proofs.PbNextARM64Advance
import Proofs.PbNextARM64Terminal
import Proofs.PbNextARM64Tenth
import Proofs.PbNextARM64Overflow
import Proofs.PbNextARM64Zero
import Proofs.PbNextARM64WireZero
import Proofs.PbNextARM64WireBytes
import Proofs.PbNextARM64WideShort
import Proofs.PbNextARM64Wide
import Proofs.PbNextARM64NarrowShort
import Proofs.PbNextARM64Narrow
import Proofs.PbNextARM64Unknown
import Proofs.PbNextARM64FixedMore
import Proofs.PbNextARM64FixedLast
import Proofs.PbNextARM64Integer
import Proofs.PbNextARM64Oversize
import Proofs.PbNextARM64Slice
import Proofs.PbNextARM64Start
import Proofs.PbNextARM64Exit
import Proofs.PbNextARM64Invariant
namespace Libp2p.PbNext.ARM64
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
  | noInput h0 => exact executeCheck (simNoInput e h inv h0)
  | enter h0 => exact executeCheck (simEnter e h inv h0)
  | short h0 => exact executeCheck (simShort e h inv h0)
  | advance h0 h1 h2 h3 => exact executeCheck (simAdvance e h inv h0 h1 h2 h3)
  | terminal h0 h1 h2 h3 => exact executeCheck (simTerminal e h inv h0 h1 h2 h3)
  | tenth h0 h1 h2 => exact executeCheck (simTenth e h inv h0 h1 h2)
  | overflow h0 h1 h2 => exact executeCheck (simOverflow e h inv h0 h1 h2)
  | zero h0 => exact executeCheck (simZero e h inv h0)
  | wireZero h0 h1 => exact executeCheck (simWireZero e h inv h0 h1)
  | wireBytes h0 h1 h2 => exact executeCheck (simWireBytes e h inv h0 h1 h2)
  | wideShort h0 h1 h2 h3 h4 => exact executeCheck (simWideShort e h inv h0 h1 h2 h3 h4)
  | wide h0 h1 h2 h3 h4 => exact executeCheck (simWide e h inv h0 h1 h2 h3 h4)
  | narrowShort h0 h1 h2 h3 h4 h5 => exact executeCheck (simNarrowShort e h inv h0 h1 h2 h3 h4 h5)
  | narrow h0 h1 h2 h3 h4 h5 => exact executeCheck (simNarrow e h inv h0 h1 h2 h3 h4 h5)
  | unknown h0 h1 h2 h3 h4 => exact executeCheck (simUnknown e h inv h0 h1 h2 h3 h4)
  | fixedMore h0 h1 h2 h3 h4 => exact executeCheck (simFixedMore e h inv h0 h1 h2 h3 h4)
  | fixedLast h0 h1 h2 h3 => exact executeCheck (simFixedLast e h inv h0 h1 h2 h3)
  | integer h0 h1 => exact executeCheck (simInteger e h inv h0 h1)
  | oversize h0 h1 h2 => exact executeCheck (simOversize e h inv h0 h1 h2)
  | slice h0 h1 h2 => exact executeCheck (simSlice e h inv h0 h1 h2)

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
  have h : Fits q 0 := Nat.zero_le _
  obtain ⟨_,path⟩ := sch.1
  obtain ⟨u,middle,report,_⟩ := executePath e h inv path
  obtain ⟨⟨loc',tr',zero,mem,abi⟩,st⟩ := finishCheck e report
  have last := loc'.run
  rw [tr'] at last
  have run := (start.append middle).append last
  refine ⟨_,⟨xs,sch,run,abi.1⟩,run,abi,zero,mem,?_⟩
  unfold Footprint
  rw [mem]
  exact ⟨st.1,st.2.2.2⟩

end Libp2p.PbNext.ARM64
