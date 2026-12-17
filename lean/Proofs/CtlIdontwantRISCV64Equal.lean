import Proofs.CtlIdontwantRISCV64Trace
import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.CtlIdontwantRISCV64Execution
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

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {i j : Fin 120}

private theorem fetch_injective {x y : Encoding} (same : Encoding.fetchResult x = Encoding.fetchResult y) :
    x = y := by
  cases x <;> cases y <;> simp_all [Encoding.fetchResult]

private theorem segment_unique {base stop : Address} {s t u : Machine} {xs ys : List Observation}
    (h : Segment base stop s xs t) (g : Segment base stop s ys u) (ht : t.regs.get? .PC = some stop) (hu : u.regs.get? .PC = some stop) : t = u := by
  induction h generalizing u ys with
  | done =>
    cases g with
    | done => rfl
    | next _ away => exact False.elim (away ht)
  | next site beforeReturn member pc fetched decoded retired tail ih =>
    cases g with
    | done => exact False.elim (beforeReturn hu)
    | next alternate _ _ _ fetched' decoded' retired' tail' =>
      have sameEncoding : site.encoding = alternate.encoding := by
        apply fetch_injective
        exact (EStateM.Result.ok.inj (fetched.symm.trans fetched')).1
      rw [sameEncoding] at decoded retired
      have sameInstr := (EStateM.Result.ok.inj (decoded.symm.trans decoded')).1
      rw [sameInstr] at retired
      have sameState := (EStateM.Result.ok.inj (retired.symm.trans retired')).2
      cases sameState
      exact ih tail' ht hu





theorem unique (h : Run c p s t) (g : Run c p s u) : t = u := by
  obtain ⟨_,_,run,pc⟩ := h
  obtain ⟨_,_,run',pc'⟩ := g
  exact segment_unique run run' pc pc'

theorem execute {xs : List Round} (e : Boundary c p s) (sch : Schedule c.q xs) :
    ∃ u, Run c p s u ∧ Segment c.base c.caller s (events c xs) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧
      u.mem = (result c p s).mem ∧ Footprint c p s u := by
  obtain ⟨t,body,stop,left,head,z⟩ := executeBody e sch
  obtain ⟨u,ret,st,pc,zero,mem⟩ := returnZero e stop z
  have seg : Segment c.base c.caller s (events c xs) u := body.append ret
  exact ⟨u,⟨xs,sch,seg,pc⟩,seg,st,pc,zero,mem,Delta.same z.safe mem⟩

theorem publicTrace : PublicTraceClaim := by
  intro c p q s t e f
  obtain ⟨xs,sch⟩ := schedule e.valid
  obtain ⟨x,left,one,_⟩ := execute e sch
  obtain ⟨y,right,two,_⟩ := execute f sch
  exact ⟨x,y,xs,left,right,sch,one,two⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨xs,sch⟩ := schedule e.valid
    obtain ⟨_,run,seg,_,_,_,_,foot⟩ := execute e sch
    exact ⟨_,run,foot,xs,sch,seg,safe e sch⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨xs,sch⟩ := schedule e.valid
    obtain ⟨_,run,_,st,pc,_,m,_⟩ := execute e sch
    exact ⟨_,run,st,pc,(st.registers .x2 rfl).trans e.stackPtr,(st.registers .x1 rfl).trans e.returnPtr,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨xs,sch⟩ := schedule e.valid
    obtain ⟨t,run,seg,st,pc,zero,m,_⟩ := execute e sch
  · exact ⟨t,run,zero,m⟩
  · exact ⟨t,run,st,pc,(st.registers .x2 rfl).trans e.stackPtr,(st.registers .x1 rfl).trans e.returnPtr⟩
  · exact ⟨t,run,fun _ other => unique other run,xs,sch,seg,cost sch⟩
  · exact ⟨t,run,zero,m⟩

end Libp2p.CtlIdontwant.RISCV64
