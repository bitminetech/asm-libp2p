import Proofs.FieldBytesRISCV64Absent
import Proofs.FieldBytesRISCV64SkipScalar
import Proofs.FieldBytesRISCV64SkipBytes
import Proofs.FieldBytesRISCV64Hit
import Requirements.FieldBytesRISCV64Equal
import Proofs.FieldBytesRISCV64NoInput
import Proofs.FieldBytesRISCV64Enter
import Proofs.FieldBytesRISCV64Short
import Proofs.FieldBytesRISCV64Advance
import Proofs.FieldBytesRISCV64Terminal
import Proofs.FieldBytesRISCV64Tenth
import Proofs.FieldBytesRISCV64Overflow
import Proofs.FieldBytesRISCV64Zero
import Proofs.FieldBytesRISCV64WireZero
import Proofs.FieldBytesRISCV64WireBytes
import Proofs.FieldBytesRISCV64WideShort
import Proofs.FieldBytesRISCV64Wide
import Proofs.FieldBytesRISCV64NarrowShort
import Proofs.FieldBytesRISCV64Narrow
import Proofs.FieldBytesRISCV64Unknown
import Proofs.FieldBytesRISCV64FixedMore
import Proofs.FieldBytesRISCV64FixedLast
import Proofs.FieldBytesRISCV64Integer
import Proofs.FieldBytesRISCV64Oversize
import Proofs.FieldBytesRISCV64Slice
import Proofs.FieldBytesRISCV64Start
import Proofs.FieldBytesRISCV64Exit
import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.FieldBytesRISCV64Invariant
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.FieldBytes.RISCV64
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

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {i j : Fin 92}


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

theorem executeSelection {o : Response} {d : Decision} {v : Option Slice} {n : Nat}
    (e : Boundary c p s) (inv : Inv c p s t n (.report o)) (sel : Selection c.q o d v) :
    ∃ u, Segment c.base c.caller t (decisionTrace c d) u ∧ After c p s u o v := by
  cases sel with
  | absent d0 =>
    exact simAbsent e inv d0
  | skipScalar d0 d1 =>
    exact simSkipScalar e inv d0 d1
  | skipBytes d0 d1 d2 =>
    exact simSkipBytes e inv d0 d1 d2
  | hit d0 d1 d2 =>
    exact simHit e inv d0 d1 d2

theorem executeSearch {n : Nat} {f : Stage} {xs : List Round} {v : Slice}
    (e : Boundary c p s) (h : Fits c.q n) (inv : Inv c p s t n f) (search : Search c.q n f xs v) :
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

theorem execute {xs : List Round} (e : Boundary c p s) (sch : Schedule c.q xs) :
    ∃ t, Run c p s t ∧ Segment c.base c.caller s (events c xs) t ∧
      Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x10 = some 0#64 ∧
      t.mem = (result c p s).mem ∧ Footprint c p s t := by
  obtain ⟨a,first,inv⟩ := beginCheck e
  have h : Fits c.q 0 := Nat.zero_le _
  obtain ⟨b,middle,final⟩ := executeSearch e h inv sch.1
  obtain ⟨u,last,kept,pc,zero,mem⟩ := finishCheck e final
  have run := (first.append middle).append last
  refine ⟨u,⟨xs,sch,run,pc⟩,run,kept,pc,zero,mem,?_⟩
  have d0 := Delta.refl p c.owned s
  have ok0 : c.writable (c.actions) := (.inl rfl)
  have d1 := Delta.word e d0 ok0 (wordOwned e ok0) ((reference c.q).start)
  have ok1 : c.writable (c.actions+8) := (.inr rfl)
  have d2 := Delta.word e d1 ok1 (wordOwned e ok1) ((reference c.q).length)
  exact d2.same mem

end Libp2p.FieldBytes.RISCV64
