import Proofs.GSSendExtRISCV64Send
noncomputable section
namespace Libp2p.GSSendExt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 360000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open SeenFind (AtByte)

theorem linkAt (e : Boundary c p s) :
    ∀ x, AtByte c.frame 8 x → c.owned x :=
  fun _ h => .inr (.inl (framePart e (i:=0) (by decide) (by simpa [word,GSRpc.word,GSAlloc.word] using h)))

theorem allocatedLink (e : Boundary c p s) (z : Reserved c p s) :
    loadWord p (allocated c p s) c.frame = c.caller :=
  (localRead e z (fun _ h => framePart e (i:=0) (by decide)
    (by simpa [word,GSRpc.word,GSAlloc.word] using h))).trans (spilledLink e)

theorem published (e : Boundary c p s) (z : Reserved c p s) (en : c.q.enabled ≠ 0)
    (nz : place c.q ≠ 0) (a : PublishArgs c p s t) :
    ∃ u, GSPush.RISCV64.Boundary c.publish p t ∧ GSPush.RISCV64.Run c.publish p t u ∧
      Ready c p s u 27 (GSPush.RISCV64.result c.publish p (filled c p s)) ∧
      Delta p c.full s u ∧ loadWord p u c.frame = c.caller := by
  have before := (fillFull e z nz).same a.mem
  have entry := publishBoundary e a before (e.valid.publish nz) (pushInputsAt e z en nz)
  obtain ⟨u,run,st,pc,sp,_,_,mem,foot⟩ := GSPush.RISCV64.verified entry
  have delta : Delta p c.publish.owned t u := foot
  have after := before.chain delta (fun _ h => .inr (.inr h))
  refine ⟨u,entry,run,⟨⟨a.stable.viaPublish st,reload e after,pc⟩,sp,
    mem.trans (pushEq p c.publish a.mem)⟩,after,?_⟩
  have loc (x : Word) (h : AtByte c.frame 8 x) := framePart e (i:=0) (x:=x) (by decide)
    (by simpa [word,GSRpc.word,GSAlloc.word] using h)
  refine (carry e delta (fun _ h => .inr (.inr h)) (linkAt e)
    (fun x hx w => e.separate x (.inr w) (loc x hx))).trans ?_
  rw [sameRead p a.mem]
  refine (Delta.read e (filledDelta e nz) (fun _ h => h.imp_right Or.inr) (linkAt e) ?_).trans
    (allocatedLink e z)
  exact fun x h w => w.elim (fun heap => e.disjoint x heap (loc x h)) (e.distinct x (.inr (loc x h)))

theorem executeBody (e : Boundary c p s)
    (h : Ready c p s t (if c.q.enabled = 0 then 27 else 6) (spills c p s))
    (state : t.regs.get? .x10 = some c.state) (arg : t.regs.get? .x11 = some c.input) :
    ∃ u, Body c p t u ∧ Ready c p s u 27 (result c p s) ∧ Delta p c.full s u ∧
      loadWord p u c.frame = c.caller := by
  by_cases en : c.q.enabled = 0
  · rw [if_pos en] at h
    have eq : result c p s = spills c p s := by rw [result,reference,if_pos en]
    rw [eq]
    refine ⟨t,by rw [Body,if_pos en],h,?_,?_⟩
    · exact ((spillDelta e).widen (fun _ w => .inl (.inr (.inl w)))).same h.mem
    rw [sameRead p h.mem]
    exact spilledLink e
  rw [if_neg en] at h
  obtain ⟨x,init,args⟩ := reserveRun e h state arg
  obtain ⟨y,bd1,run1,r,z⟩ := allocatedRun e args
  obtain ⟨v,mid,nextStep,ar,off⟩ := check e z r
  simp only [Body,if_neg en]
  by_cases skip : place c.q = 0
  · rw [if_pos skip] at nextStep
    have eq : result c p s = allocated c p s := by
      simp only [result,reference,en,skip,↓reduceIte,allocated,saved]
    rw [eq]
    refine ⟨v,⟨x,y,v,init,bd1,run1,mid,?_⟩,nextStep,(z.full e).same nextStep.mem,?_⟩
    · rw [Dispatch,if_pos skip]
    rw [sameRead p nextStep.mem]
    exact allocatedLink e z
  rw [if_neg skip] at nextStep
  obtain ⟨w,prep,params⟩ := send e z skip nextStep ar off
  obtain ⟨u,bd2,run2,ready,delta,link⟩ := published e z en skip params
  have eq : result c p s = GSPush.RISCV64.result c.publish p (filled c p s) := by
    simp only [result,reference,en,skip,↓reduceIte,filled,allocated,saved]
  rw [eq]
  refine ⟨u,⟨x,y,v,init,bd1,run1,mid,?_⟩,ready,delta,link⟩
  rw [Dispatch,if_neg skip]
  exact ⟨w,prep,bd2,run2⟩

end Libp2p.GSSendExt.RISCV64
