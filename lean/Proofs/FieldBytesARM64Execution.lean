import Proofs.FieldBytesARM64Absent
import Proofs.FieldBytesARM64SkipScalar
import Proofs.FieldBytesARM64SkipBytes
import Proofs.FieldBytesARM64Hit
import Proofs.FieldBytesARM64NoInput
import Proofs.FieldBytesARM64Enter
import Proofs.FieldBytesARM64Short
import Proofs.FieldBytesARM64Advance
import Proofs.FieldBytesARM64Terminal
import Proofs.FieldBytesARM64Tenth
import Proofs.FieldBytesARM64Overflow
import Proofs.FieldBytesARM64Zero
import Proofs.FieldBytesARM64WireZero
import Proofs.FieldBytesARM64WireBytes
import Proofs.FieldBytesARM64WideShort
import Proofs.FieldBytesARM64Wide
import Proofs.FieldBytesARM64NarrowShort
import Proofs.FieldBytesARM64Narrow
import Proofs.FieldBytesARM64Unknown
import Proofs.FieldBytesARM64FixedMore
import Proofs.FieldBytesARM64FixedLast
import Proofs.FieldBytesARM64Integer
import Proofs.FieldBytesARM64Oversize
import Proofs.FieldBytesARM64Slice
import Proofs.FieldBytesARM64Start
import Proofs.FieldBytesARM64Exit
import Proofs.FieldBytesARM64Invariant
namespace Libp2p.FieldBytes.ARM64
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

theorem executeSelection {o : Response} {d : Decision} {v : Option Slice} {n : Nat}
    (e : CallBoundary b s q) (inv : Inv b s t q n (.report o)) (sel : Selection q o d v) :
    ∃ u, Segment b t ((decidePath d).map (event b s q 0)) u ∧ After b s u q o v := by
  cases sel with
  | absent d0 =>
    obtain ⟨loc,tr,next⟩ := simAbsent e inv d0
    have run := loc.run
    rw [tr] at run
    exact ⟨_,run,next⟩
  | skipScalar d0 d1 =>
    obtain ⟨loc,tr,next⟩ := simSkipScalar e inv d0 d1
    have run := loc.run
    rw [tr] at run
    exact ⟨_,run,next⟩
  | skipBytes d0 d1 d2 =>
    obtain ⟨loc,tr,next⟩ := simSkipBytes e inv d0 d1 d2
    have run := loc.run
    rw [tr] at run
    exact ⟨_,run,next⟩
  | hit d0 d1 d2 =>
    obtain ⟨loc,tr,next⟩ := simHit e inv d0 d1 d2
    have run := loc.run
    rw [tr] at run
    exact ⟨_,run,next⟩

theorem executeSearch {n : Nat} {f : Stage} {xs : List Round} {v : Slice}
    (e : CallBoundary b s q) (h : Fits q n) (inv : Inv b s t q n f) (p : Search q n f xs v) :
    ∃ u, Segment b t (xs.flatMap (roundTrace b s q)) u ∧ EndReady b s u q v := by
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

theorem execute {xs : List Round} (e : CallBoundary b s q) (sch : Schedule q xs) :
    ∃ t, Run b s t q ∧ Segment b s (events b s q xs) t ∧ Preserved s t ∧
      ptr t = 0 ∧ t.mem = result s q ∧ Footprint s t q := by
  obtain ⟨loc,tr,inv⟩ := beginCheck e
  have start := loc.run
  rw [tr] at start
  have h : Fits q 0 := Nat.zero_le _
  obtain ⟨u,middle,report⟩ := executeSearch e h inv sch.1
  obtain ⟨⟨loc',tr',zero,mem,abi⟩,st⟩ := finishCheck e report
  have last := loc'.run
  rw [tr'] at last
  have run := (start.append middle).append last
  refine ⟨_,⟨xs,sch,run,abi.1⟩,run,abi,zero,mem,?_⟩
  unfold Footprint
  rw [mem]
  exact ⟨st.1,st.2.2.2⟩

end Libp2p.FieldBytes.ARM64
