import Proofs.FanoutMaintainARM64Setup
import Models.FanoutMaintainARM64Permute
import Proofs.ShuffleARM64Equal

namespace Libp2p.FanoutMaintain.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


theorem invokeDraw (e : Boundary c s) (h : DrawAt c s t) (d : Collected c.a t.mem)
    (empty : (retained c.a.q).length < goal c.a.q) :
    ∃ u, DrawRun c t u ∧ At c s u (c.base+264) ∧ Drawn c.a u.mem ∧
      u.mem.read64 (c.rangePtr+8) = word (pool c.a.q).length := by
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
  have first : t.mem.read64 c.rangePtr = 0 := h.first
  have size : t.mem.read64 (c.rangePtr+8) = word (pool c.a.q).length := h.size
  have input : DrawInput c.a (plan c t) t.mem := by
    refine DrawInput.make list ?_ ?_ drbg orig.seed orig.contents
    · simp only [plan,Shuffle.ARM64.buffers]
      rw [range,first]; rfl
    · simp only [plan,Shuffle.ARM64.buffers]
      rw [range,size,len]
  obtain ⟨u,ran,_,result,abi⟩ := Shuffle.ARM64.verified entry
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
      u.mem.read8 x = t.mem.read8 x := by
    have safe : ¬(plan c t).Writes x := fun hw => (touched x hw).elim nx nr
    simp only [Arm64.Memory.read8,result.frame.cells _ safe]
  have frame : Same c s u.mem := Shuffle.Delta.trans h.frame (result.frame.mono owned)
  obtain ⟨nv,st,sp,pc,live⟩ := abi
  have keep : kept s u := by
    refine ⟨st.trans h.keep.1,?_⟩
    intro j lo hi
    have eq := congrFun nv ⟨j.toNat-18,by omega⟩
    have idx : BitVec.ofNat 5 (18 + (j.toNat-18)) = j := by
      rw [show 18 + (j.toNat-18) = j.toNat by omega,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    simp only [Crypto.ARM64.Imported.nonvolatile,idx] at eq
    exact eq.trans (h.keep.2 j lo hi)
  have away : Guarded c.a t.mem u.mem (Reordered c.a) := by
    intro x hx no
    exact outside x (fun hn => e.stackApart _ (covers.within hn (by decide)) hx) no
  have preserve : ∀ x, covers c.frame 96 x → ¬Reordered c.a x →
      u.mem.read8 x = t.mem.read8 x :=
    fun x hx => outside x (e.splitStack _ hx)
  have saved := h.saved.reordered e preserve
  have lastWord : Unchanged t.mem u.mem (c.rangePtr+8) 8 := by
    have eq : c.rangePtr+8 = c.frame+88 := by simp [Call.rangePtr,BitVec.add_assoc]
    rw [eq]
    intro x hx
    apply preserve x (covers.slice (i:=88) hx (by decide))
    exact fun hr => e.stackApart _ (e.slot _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) _ hx) (Args.writesData e.geometry hr.writes)
  refine ⟨u,exec,⟨⟨live,frame,keep,saved⟩,?_,?_⟩,
    d.drawn e.geometry away count values,lastWord.whole.trans h.size⟩
  · exact pc.trans link
  · exact sp.trans stack

end Libp2p.FanoutMaintain.ARM64
