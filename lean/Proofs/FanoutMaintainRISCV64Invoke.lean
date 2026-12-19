import Proofs.FanoutMaintainRISCV64Setup
import Models.FanoutMaintainRISCV64Permute
import Proofs.ShuffleRISCV64Equal
import Proofs.FanoutMaintainRISCV64Bridge
noncomputable section

namespace Libp2p.FanoutMaintain.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


theorem inStack {x : Word} (h : covers c.frame 96 x) : c.stackBytes x := by
  apply covers.slice (i := 656) (n:=96) _ (by decide)
  simpa [word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using h

theorem invokeDraw (e : Boundary c p s) (h : DrawAt c p s t) (d : Collected c.a (view p t))
    (empty : (retained c.a.q).length < goal c.a.q) :
    ∃ u, DrawRun c t u ∧ At c p s u (c.base+300) ∧ Drawn c.a (view p u) ∧
      (view p u).read64 (c.rangePtr+8) = word (pool c.a.q).length := by
  have len : (word (pool c.a.q).length).toNat = (pool c.a.q).length := by
    have := e.geometry.count
    have := pool_bound c.a.q
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨entry,grant,nest⟩ := e.drawEnvironment t h.stable h.frame h.pc h.stack h.link h.list h.range h.drbg
    ((readView _ _ _).trans h.first) ((readView _ _ _).trans h.size)
  have link := Option.some.inj ((gpr1 entry.view).symm.trans h.link)
  have stack := Option.some.inj ((gpr2 entry.view).symm.trans h.stack)
  have list := Option.some.inj ((gpr10 entry.view).symm.trans h.list)
  have range := Option.some.inj ((gpr11 entry.view).symm.trans h.range)
  have drbg := Option.some.inj ((gpr12 entry.view).symm.trans h.drbg)
  have transfer : Untouched c.a (view p t) (c.cpu t).mem :=
    fun x hx => (viewCell e entry.view (grant _ (e.data x hx))).symm
  have orig := transfer.collected e.geometry d
  have passed (x) (hx : c.localWord x) : Unchanged (view p t) (c.cpu t).mem x 8 :=
    fun y hy => (viewCell e entry.view (grant _ (e.stack _ (e.slot _ hx _ hy)))).symm
  have first := (passed c.rangePtr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))).whole.trans h.first
  have last : c.localWord (c.rangePtr+8) := by
    have eq : c.rangePtr+8 = c.frame+72 := by simp [Call.rangePtr,BitVec.add_assoc]
    rw [eq]; exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  have size := (passed _ last).whole.trans h.size
  have input : DrawInput c.a (plan c t) (c.cpu t).mem := by
    refine DrawInput.make list ?_ ?_ drbg orig.seed orig.contents
    · simp only [plan,Shuffle.RISCV64.buffers]
      rw [range,first]; rfl
    · simp only [plan,Shuffle.RISCV64.buffers]
      rw [range,size,len]
  obtain ⟨v,u,ran,_,result,abi⟩ := Shuffle.RISCV64.verified entry
  have exec : DrawRun c t u :=
    ⟨entry,link,stack,range,input.data,input.drbg,input.first,input.count,input.key,input.counter,⟨v,ran⟩⟩
  obtain ⟨count,values⟩ := input.result e.geometry empty result
  have touched (x) (hx : (plan c t).Writes x) : c.nested x ∨ Reordered c.a x := by
    rcases input.touched hx with hx|hx
    · exact .inl (nest _ hx)
    · exact .inr hx
  have owned (x) (hx : (plan c t).Writes x) : c.owned x := by
    rcases touched _ hx with hn|hr
    · exact .inl (covers.within hn (by decide))
    · exact .inr hr.writes
  have outside (x) (nx : ¬c.nested x) (nr : ¬Reordered c.a x) :
      v.mem.read8 x = (c.cpu t).mem.read8 x := by
    have safe : ¬(plan c t).Writes x := fun hw => (touched x hw).elim nx nr
    simp only [Arm64.Memory.read8,result.frame.cells _ safe]
  obtain ⟨save,sp,pc,_,system,after⟩ := abi
  have grant' (x) (hx : p.ordinary x) := result.frame.read _ _ (grant x hx)
  have stable := h.stable.draw entry.view after system save grant'
  have frame : Same c p s u := by
    intro x hx no
    refine Eq.trans ?_ (h.frame x hx no)
    rw [ramCell entry.view (grant _ hx),ramCell after (grant' _ hx)]
    simp only [Arm64.Memory.read8,result.frame.cells x (fun hw => no (owned _ hw))]
  have raw (x) (hx : p.ordinary x) (hn : ¬c.nested x) (hr : ¬Reordered c.a x) :
      (view p u).read8 x = (view p t).read8 x := by
    rw [viewCell e after (grant' _ hx),viewCell e entry.view (grant _ hx),outside x hn hr]
  have out : Untouched c.a (view p u) v.mem :=
    fun x hx => (viewCell e after (grant' _ (e.data x hx))).symm
  have cell : Unchanged (view p u) v.mem (c.a.drbg+32) 8 :=
    (out.buffer (p:=c.a.drbg) (n:=40) (by simp [Args.buffers])).part (i:=32) (by decide)
  have item (j) (hj : j < limit c.a.q) : Unchanged (view p u) v.mem (c.a.item j) 4 := by
    have := limit_bound c.a.q
    have := e.geometry.count
    exact (out.buffer (p:=c.a.list) (n:=262144) (by simp [Args.buffers])).part (i:=4*j) (by omega)
  have away : Guarded c.a (view p t) (view p u) (Reordered c.a) := by
    intro x hx no
    exact raw x (e.data x hx) (fun hn => e.stackApart _ (covers.within hn (by decide)) hx) no
  have preserve : ∀ x, covers c.frame 96 x → ¬Reordered c.a x →
      (view p u).read8 x = (view p t).read8 x :=
    fun x hx => raw x (e.stack _ (inStack hx)) (e.splitStack _ hx)
  have saved := h.saved.reordered e preserve
  have lastWord : Unchanged (view p t) (view p u) (c.rangePtr+8) 8 := by
    have eq : c.rangePtr+8 = c.frame+72 := by simp [Call.rangePtr,BitVec.add_assoc]
    rw [eq]
    intro x hx
    apply preserve x (covers.slice (i:=72) hx (by decide))
    exact fun hr => e.stackApart _ (e.slot _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) _ hx) (Args.writesData e.geometry hr.writes)
  refine ⟨u,exec,⟨⟨stable,frame,saved⟩,?_,?_⟩,
    d.drawn e.geometry away (cell.whole.symm.trans count)
      (fun j hj => (item j hj).half.symm.trans (values j hj)),lastWord.whole.trans h.size⟩
  · exact after.regs.pc.trans (congrArg some (pc.trans link))
  · exact (gpr2 after).trans (congrArg some (sp.trans stack))

end Libp2p.FanoutMaintain.RISCV64
