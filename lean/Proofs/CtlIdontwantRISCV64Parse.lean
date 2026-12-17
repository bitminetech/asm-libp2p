import Proofs.CtlIdontwantRISCV64NoInput
import Proofs.CtlIdontwantRISCV64Enter
import Proofs.CtlIdontwantRISCV64Short
import Proofs.CtlIdontwantRISCV64Advance
import Proofs.CtlIdontwantRISCV64Terminal
import Proofs.CtlIdontwantRISCV64Tenth
import Proofs.CtlIdontwantRISCV64Overflow
import Proofs.CtlIdontwantRISCV64Zero
import Proofs.CtlIdontwantRISCV64WireZero
import Proofs.CtlIdontwantRISCV64WireBytes
import Proofs.CtlIdontwantRISCV64WideShort
import Proofs.CtlIdontwantRISCV64Wide
import Proofs.CtlIdontwantRISCV64NarrowShort
import Proofs.CtlIdontwantRISCV64Narrow
import Proofs.CtlIdontwantRISCV64Unknown
import Proofs.CtlIdontwantRISCV64FixedMore
import Proofs.CtlIdontwantRISCV64FixedLast
import Proofs.CtlIdontwantRISCV64Integer
import Proofs.CtlIdontwantRISCV64Oversize
import Proofs.CtlIdontwantRISCV64Slice
import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.CtlIdontwantRISCV64Invariant
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.CtlIdontwant.RISCV64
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

variable {z : Machine}


theorem executeStep {j k : Nat} {l : Label} {f g : Stage} (e : Boundary c p s)
    (data : ∀ k, k < c.q.input.length → (p.view z).byteAt (source c.q c.request+word k) = byteAt c.q k)
    (h : Fits c.q j) (inv : Inv prev z c p s t j f) (step : Step c.q j f l k g) :
    ∃ u, Segment c.base c.caller t (blockTrace c l) u ∧ Inv prev z c p s u k g := by
  cases step with
  | noInput h0 => exact simNoInput e h inv h0
  | enter h0 => exact simEnter e h inv h0
  | short h0 => exact simShort e h inv h0
  | advance h0 h1 h2 h3 => exact simAdvance e data h inv h0 h1 h2 h3
  | terminal h0 h1 h2 h3 => exact simTerminal e data h inv h0 h1 h2 h3
  | tenth h0 h1 h2 => exact simTenth e data h inv h0 h1 h2
  | overflow h0 h1 h2 => exact simOverflow e data h inv h0 h1 h2
  | zero h0 => exact simZero e h inv h0
  | wireZero h0 h1 => exact simWireZero e h inv h0 h1
  | wireBytes h0 h1 h2 => exact simWireBytes e h inv h0 h1 h2
  | wideShort h0 h1 h2 h3 h4 => exact simWideShort e h inv h0 h1 h2 h3 h4
  | wide h0 h1 h2 h3 h4 => exact simWide e h inv h0 h1 h2 h3 h4
  | narrowShort h0 h1 h2 h3 h4 h5 => exact simNarrowShort e h inv h0 h1 h2 h3 h4 h5
  | narrow h0 h1 h2 h3 h4 h5 => exact simNarrow e h inv h0 h1 h2 h3 h4 h5
  | unknown h0 h1 h2 h3 h4 => exact simUnknown e h inv h0 h1 h2 h3 h4
  | fixedMore h0 h1 h2 h3 h4 => exact simFixedMore e data h inv h0 h1 h2 h3 h4
  | fixedLast h0 h1 h2 h3 => exact simFixedLast e data h inv h0 h1 h2 h3
  | integer h0 h1 => exact simInteger e h inv h0 h1
  | oversize h0 h1 h2 => exact simOversize e h inv h0 h1 h2
  | slice h0 h1 h2 => exact simSlice e h inv h0 h1 h2

theorem executePath {j k : Nat} {xs : List Label} {f g : Stage} (e : Boundary c p s)
    (data : ∀ k, k < c.q.input.length → (p.view z).byteAt (source c.q c.request+word k) = byteAt c.q k)
    (h : Fits c.q j) (inv : Inv prev z c p s t j f) (path : Path c.q j f xs k g) :
    ∃ u, Segment c.base c.caller t (xs.flatMap (blockTrace c)) u ∧ Inv prev z c p s u k g ∧ Fits c.q k := by
  induction path generalizing t with
  | stop => exact ⟨t,.done _,inv,h⟩
  | next step _ ih =>
    obtain ⟨v,one,next⟩ := executeStep e data h inv step
    obtain ⟨w,tail,fin,fit⟩ := ih (step.fits h) next
    exact ⟨w,one.append tail,fin,fit⟩


end Libp2p.CtlIdontwant.RISCV64
