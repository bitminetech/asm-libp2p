import Proofs.FanoutMaintainX86_64Setup
import Models.FanoutMaintainX86_64Permute
import Proofs.ShuffleX86_64Equal

namespace Libp2p.FanoutMaintain.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


theorem sameKept (abi : RandomBelow.X86_64.saved t u) : kept u = kept t := by
  have p := abi.1
  simp only [Crypto.X86_64.platformState,Prod.mk.injEq] at p
  obtain ⟨a,b,d,g,k,_⟩ := p
  have q0 : u.regs.rbx = t.regs.rbx := abi.2 0
  have q1 : u.regs.rbp = t.regs.rbp := abi.2 1
  have q2 : u.regs.r12 = t.regs.r12 := abi.2 2
  have q3 : u.regs.r13 = t.regs.r13 := abi.2 3
  have q4 : u.regs.r14 = t.regs.r14 := abi.2 4
  have q5 : u.regs.r15 = t.regs.r15 := abi.2 5
  simp [kept,a,b,d,g,k,q0,q1,q2,q3,q4,q5]

theorem invokeDraw (e : Boundary rights c s) (h : DrawAt c s t) (d : Collected c.a (view t.mem))
    (empty : (retained c.a.q).length < goal c.a.q) :
    ∃ u, DrawRun c t u ∧ At c s u (c.base+317) ∧ Drawn c.a (view u.mem) ∧
      (view u.mem).read64 (c.rangePtr+8) = word (pool c.a.q).length := by
  have len : (word (pool c.a.q).length).toNat = (pool c.a.q).length := by
    have := e.geometry.count
    have := pool_bound c.a.q
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨entry,nest⟩ := e.drawEnvironment t h.frame h.pc h.live h.stack h.link h.list h.range h.drbg
    h.first h.size
  have orig := d
  have link := h.link
  have stack := h.stack
  have list := h.list
  have range := h.range
  have drbg := h.drbg
  have first : (byteView t.mem).read64 c.rangePtr = 0 := h.first
  have size : (byteView t.mem).read64 (c.rangePtr+8) = word (pool c.a.q).length := h.size
  have input : DrawInput c.a (plan c t) (byteView t.mem) := by
    refine DrawInput.make list ?_ ?_ drbg orig.seed orig.contents
    · simp only [plan,Shuffle.X86_64.buffers]
      rw [range,first]; rfl
    · simp only [plan,Shuffle.X86_64.buffers]
      rw [range,size,len]
  obtain ⟨u,ran,_,result,abi⟩ := Shuffle.X86_64.verified entry
  have exec : DrawRun c t u :=
    ⟨entry,link,stack,range,input.data,input.drbg,input.first,input.count,input.key,input.counter,ran⟩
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
      (byteView u.mem).read8 x = (byteView t.mem).read8 x := by
    have safe : ¬(plan c t).Writes x := fun hw => (touched x hw).elim nx nr
    simp only [Arm64.Memory.read8,result.frame.cells _ safe]
  have frame : Same c s u.mem := by
    intro x no
    refine Eq.trans ?_ (h.frame x no)
    have hx : ¬(plan c t).Writes x := fun hw => no (owned _ hw)
    change (byteView u.mem).read8 x = (byteView t.mem).read8 x
    simp only [Arm64.Memory.read8,result.frame.cells _ hx]
  obtain ⟨sv,pc,sp,live⟩ := abi
  have keep := (sameKept sv).trans h.keep
  have away : Guarded c.a (view t.mem) (view u.mem) (Reordered c.a) := by
    intro x hx no
    exact outside x (fun hn => e.stackApart _ (covers.within hn (by decide)) hx) no
  have preserve : ∀ x, covers c.frame 88 x → ¬Reordered c.a x →
      (view u.mem).read8 x = (view t.mem).read8 x :=
    fun x hx => outside x (e.splitStack _ hx)
  have saved := h.saved.reordered e preserve
  have lastWord : Unchanged (view t.mem) (view u.mem) (c.rangePtr+8) 8 := by
    have eq : c.rangePtr+8 = c.frame+72 := by simp [Call.rangePtr,BitVec.add_assoc]
    rw [eq]
    intro x hx
    apply preserve x (covers.slice (i:=72) hx (by decide))
    exact fun hr => e.stackApart _ (e.slot _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) _ hx) (Args.writesData e.geometry hr.writes)
  refine ⟨u,exec,⟨⟨live,frame,keep,saved⟩,?_,?_⟩,
    d.drawn e.geometry away count values,lastWord.whole.trans h.size⟩
  · exact pc.trans link
  · rw [sp,stack]; simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]

end Libp2p.FanoutMaintain.X86_64
