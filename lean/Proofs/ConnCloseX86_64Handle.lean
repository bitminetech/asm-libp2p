import Proofs.ConnCloseX86_64Teardown
import Models.ConnCloseX86_64Handle
import Proofs.ConnCloseX86_64Blocks
import Proofs.ConnCloseX86_64Branch0
import Proofs.ConnHandleX86_64Equal

namespace Libp2p.ConnClose.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1100000
set_option linter.unusedSimpArgs false

theorem carry {before : States c.a} (h : before (project c.a m)) (w : Untouched c.a m n) :
    before (project c.a n) := by
  have eq : project c.a n = project c.a m := funext fun x => w x.val x.property
  rw [eq]
  exact h

theorem invokeHandle (e : Boundary rights c s) (env : HandleEnvironment c s)
    (h : Held c s t) (site : MakehandleSite c t)
    (prev : marked c s (project c.a (view t.mem)))
    (hdr : (view t.mem).read64 c.a.connection = closingWord c.a.q.header)
    (live : active c.a.q) :
    ∃ u, HandleRun c t u ∧ At c s u (c.base+111) ∧
      Untouched c.a (view t.mem) (view u.mem) ∧
      (view u.mem).read64 (c.frame+48) = c.a.q.send.handle := by
  obtain ⟨en,inside⟩ := env t h.frame h.live site prev
  have low : (closingWord c.a.q.header).setWidth 32 = c.a.q.header.setWidth 32 := by
    unfold closingWord
    rw [BitVec.setWidth_add _ _ (by decide),show ((7#64) <<< 32).setWidth 32 = 0#32 by decide,BitVec.add_zero]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight]
    simp [Nat.blt,show ¬32+j < 32 by omega, show 32+j < 64 by omega,hj,show j < 64 by omega]
  obtain ⟨u,run,_,_,det⟩ := ConnHandle.X86_64.equal.termination _ _ _ _ en
  obtain ⟨v,rv,_,post,output⟩ := ConnHandle.X86_64.equal.reference _ _ _ _ en
  cases (det _ rv).symm
  obtain ⟨v,rv,pc,sp,status,reg⟩ := ConnHandle.X86_64.equal.abi _ _ _ _ en
  cases (det _ rv).symm
  obtain ⟨v,rv,_,env'⟩ := ConnHandle.X86_64.equal.effects _ _ _ _ en
  cases (det _ rv).symm
  obtain ⟨v,rv,away,_⟩ := ConnHandle.X86_64.equal.memorySafety _ _ _ _ en
  cases (det _ rv).symm
  have keep : kept u = kept s := by
    apply Eq.trans _ h.keep
    simp only [VarintLength.X86_64.ambient,Prod.mk.injEq] at env'
    simp only [kept,ScoreMeshLeave.X86_64.saved,Prod.mk.injEq]
    exact ⟨⟨reg .rbx (by simp [ConnHandle.X86_64.Preserved]),reg .rbp (by simp [ConnHandle.X86_64.Preserved]),reg .r12 (by simp [ConnHandle.X86_64.Preserved]),reg .r13 (by simp [ConnHandle.X86_64.Preserved]),
      reg .r14 (by simp [ConnHandle.X86_64.Preserved]),reg .r15 (by simp [ConnHandle.X86_64.Preserved]),env'.1,env'.2.1,by rw [env'.2.2.1],env'.2.2.2.2⟩,
      by rw [env'.2.2.2.1]⟩
  have top : u.regs.rsp = c.frame := by rw [sp,site.stack]; simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  change peek u.mem t.regs.rdx = _ at output
  rw [site.output,readView,ConnHandle.X86_64.result,site.state] at output
  rw [show ∀ (m : Mem) (x : Word), (m.readSize .d x).setWidth 32 = ((view m).read64 x).setWidth 32 by
    intro m x
    rw [Crypto.X86_64.byteView_read32]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [view,Arm64.Memory.read32,Arm64.Memory.read64,BitVec.getLsbD_append,BitVec.getLsbD_setWidth,decide_eq_true hk,Bool.true_and]
    all_goals repeat' first | rfl | omega | split] at output
  have value : (view u.mem).read64 (c.frame+48) = c.a.q.send.handle := by
    refine output.trans ?_
    change ConnHandle.expected c.a.q.pick (((view t.mem).read64 c.a.connection).setWidth 32) = _
    rw [hdr,low,(e.geometry.notification live).2.2]
  let region := fun x => c.nested x ∨ covers (c.frame+48) 8 x
  have outside (x : Word) (no : ¬region x) :
      u.mem.read x = t.mem.read x := by
    apply away x (fun h => no (.inl (inside x h)))
    intro h
    apply no
    right
    rw [← site.output]
    exact h
  have unchanged (x : Word) (no : ¬region x) : (view u.mem).read8 x = (view t.mem).read8 x := by
    exact outside x no
  have onStack (x : Word) (h : region x) : c.stackBytes x :=
    h.elim nestedStack (e.slot _ ⟨48,by decide,by decide,by decide,rfl⟩ x)
  have intact : Untouched c.a (view t.mem) (view u.mem) :=
    fun x hx => unchanged x (fun bad => e.stackApart x (onStack x bad) hx)
  have saved : Slots c s (view u.mem) := by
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
  have frame : Same c s u.mem := fun x no => (outside x (sub x no)).trans (h.frame x no)
  exact ⟨u,⟨en,site,run⟩,⟨⟨status,frame,keep,saved⟩,pc.trans site.link,top⟩,intact,value⟩

end Libp2p.ConnClose.X86_64
