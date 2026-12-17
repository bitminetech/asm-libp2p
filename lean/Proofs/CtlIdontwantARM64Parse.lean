import Proofs.CtlIdontwantARM64NoInput
import Proofs.CtlIdontwantARM64Enter
import Proofs.CtlIdontwantARM64Short
import Proofs.CtlIdontwantARM64Advance
import Proofs.CtlIdontwantARM64Terminal
import Proofs.CtlIdontwantARM64Tenth
import Proofs.CtlIdontwantARM64Overflow
import Proofs.CtlIdontwantARM64Zero
import Proofs.CtlIdontwantARM64WireZero
import Proofs.CtlIdontwantARM64WireBytes
import Proofs.CtlIdontwantARM64WideShort
import Proofs.CtlIdontwantARM64Wide
import Proofs.CtlIdontwantARM64NarrowShort
import Proofs.CtlIdontwantARM64Narrow
import Proofs.CtlIdontwantARM64Unknown
import Proofs.CtlIdontwantARM64FixedMore
import Proofs.CtlIdontwantARM64FixedLast
import Proofs.CtlIdontwantARM64Integer
import Proofs.CtlIdontwantARM64Oversize
import Proofs.CtlIdontwantARM64Slice
import Proofs.CtlIdontwantARM64Invariant
namespace Libp2p.CtlIdontwant.ARM64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

variable {prev : Word} {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem executeCheck {j : Nat} {l : Label} {f : Stage}
    (c : Check prev b s t q l j f) :
    ∃ u, Segment b t (blockTrace b s q l) u ∧ Inv prev b s u q j f := by
  obtain ⟨loc,tr,inv⟩ := c
  have run := loc.run
  rw [tr] at run
  exact ⟨_,run,inv⟩

theorem executeStep {j k : Nat} {l : Label} {f g : Stage} (e : Reader b s q)
    (h : Fits q j) (inv : Inv prev b s t q j f) (step : Step q j f l k g) :
    ∃ u, Segment b t (blockTrace b s q l) u ∧ Inv prev b s u q k g := by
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

theorem executePath {j k : Nat} {xs : List Label} {f g : Stage} (e : Reader b s q)
    (h : Fits q j) (inv : Inv prev b s t q j f) (p : Path q j f xs k g) :
    ∃ u, Segment b t (xs.flatMap (blockTrace b s q)) u ∧ Inv prev b s u q k g ∧ Fits q k := by
  induction p generalizing t with
  | stop => exact ⟨t,.stop _,inv,h⟩
  | next step _ ih =>
    obtain ⟨u,one,next⟩ := executeStep e h inv step
    obtain ⟨v,tail,fin,fit⟩ := ih (step.fits h) next
    exact ⟨v,one.append tail,fin,fit⟩


end Libp2p.CtlIdontwant.ARM64
