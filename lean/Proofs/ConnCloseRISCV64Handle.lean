import Proofs.ConnCloseRISCV64Teardown
import Models.ConnCloseRISCV64Handle
import Proofs.ConnCloseRISCV64Blocks
import Proofs.ConnCloseRISCV64Branch0
import Proofs.ConnHandleRISCV64Equal
noncomputable section

namespace Libp2p.ConnClose.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1100000
set_option linter.unusedSimpArgs false

theorem carry {before : States c.a} (h : before (project c.a m)) (w : Untouched c.a m n) :
    before (project c.a n) := by
  have eq : project c.a n = project c.a m := funext fun x => w x.val x.property
  rw [eq]
  exact h

theorem invokeHandle (e : Boundary c p s) (env : HandleEnvironment c p s)
    (h : Held c p s t) (site : MakehandleSite c t)
    (prev : marked c p s (project c.a (view p t)))
    (hdr : (view p t).read64 c.a.connection = closingWord c.a.q.header)
    (live : active c.a.q) :
    ∃ u, HandleRun c p t u ∧ At c p s u (c.base+112) ∧
      Untouched c.a (view p t) (view p u) ∧
      (view p u).read64 (c.frame+48) = c.a.q.send.handle := by
  obtain ⟨en,inside⟩ := env t h.stable h.frame site prev
  have low : (closingWord c.a.q.header).setWidth 32 = c.a.q.header.setWidth 32 := by
    unfold closingWord
    rw [BitVec.setWidth_add _ _ (by decide),show ((7#64) <<< 32).setWidth 32 = 0#32 by decide,BitVec.add_zero]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight]
    simp [Nat.blt,show ¬32+j < 32 by omega, show 32+j < 64 by omega,hj,show j < 64 by omega]
  obtain ⟨u,run,pc,det⟩ := ConnHandle.RISCV64.equal.termination _ _ _ en
  obtain ⟨v,rv,_,_,sp,_⟩ := ConnHandle.RISCV64.equal.abi _ _ _ en
  cases (det _ rv).symm
  obtain ⟨v,rv,_,st,output,away⟩ := ConnHandle.RISCV64.equal.disclosure _ _ _ en
  cases (det _ rv).symm
  have pass : Stable p t u := by
    refine ⟨fun r hr _ _ => st.registers r (by cases r <;> first | rfl | contradiction),
      st.tags,st.effects,st.cycles,st.choices,st.ordinary,?_⟩
    rw [st.registers .fcsr rfl,st.registers .mstatus rfl]
    exact .same _ _
  change loadWord p u (c.frame+48) = ConnHandle.expected c.a.q.pick
    ((loadWord p t c.a.connection).setWidth 32) at output
  rw [readView,readView] at output
  have value : (view p u).read64 (c.frame+48) = c.a.q.send.handle := by
    refine output.trans ?_
    change ConnHandle.expected c.a.q.pick (((view p t).read64 c.a.connection).setWidth 32) = _
    rw [hdr,low,(e.geometry.notification live).2.2]
  let region := fun x => c.nested x ∨ covers (c.frame+48) 8 x
  have outside (x : Word) (no : ¬region x) : u.mem[x.toNat]? = t.mem[x.toNat]? := by
    apply away
    rintro a ha ⟨y,hy,eq⟩
    rw [e.flat] at eq
    subst y
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact no (.inl (inside x hy))
    · apply no
      right
      change (c.frame+48 : Word).toNat ≤ x.toNat ∧ x.toNat < (c.frame+48 : Word).toNat + 8 at hy
      refine ⟨x.toNat-(c.frame+48 : Word).toNat,by omega,?_⟩
      rw [← BitVec.toNat_inj,BitVec.toNat_add,word,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show x.toNat-(c.frame+48 : Word).toNat < 2^64 by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
  have unchanged (x : Word) (no : ¬region x) : (view p u).read8 x = (view p t).read8 x :=
    asByte e (outside x no)
  have onStack (x : Word) (h : region x) : c.stackBytes x :=
    h.elim nestedStack (e.slot _ ⟨48,by decide,by decide,by decide,rfl⟩ x)
  have intact : Untouched c.a (view p t) (view p u) :=
    fun x hx => unchanged x (fun bad => e.stackApart x (onStack x bad) hx)
  have saved : Slots c s (view p u) := by
    apply h.saved.retain
    intro j lo hi aligned
    apply Unchanged.whole
    intro y hy
    apply unchanged
    rintro (hn|hw)
    · exact e.splitStack y (hy.slice (by omega)) hn
    · apply e.isolated _ ⟨48,by decide,by decide,by decide,rfl⟩ _ ⟨j,lo,by omega,aligned,rfl⟩ _ y hy hw
      intro eq
      have k : word j = word 48 := by simpa [word] using eq.symm
      have eq' := congrArg BitVec.toNat k
      simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega),Nat.mod_eq_of_lt (show 48 < 2^64 by decide)] at eq'
      omega
  have sub (x : Word) (no : ¬c.owned x) : ¬region x := fun h => no (.inl (onStack x h))
  have frame : Same c p s u := fun x ord no => Eq.trans (outside x (sub x no)) (h.frame x ord no)
  exact ⟨u,⟨en,site,run⟩,⟨⟨chainStable h.stable pass,frame,saved⟩,pc,sp⟩,intact,value⟩

end Libp2p.ConnClose.RISCV64
