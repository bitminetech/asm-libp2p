import Proofs.OnDialFailedX86_64Invoke0
import Models.OnDialFailedX86_64Search
import Proofs.OnDialFailedX86_64Blocks
import Proofs.OnDialFailedX86_64Branch0
import Proofs.ConnX86_64Equal

namespace Libp2p.OnDialFailed.X86_64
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

theorem invokeSearch (e : Boundary rights c s) (env : SearchEnvironment c s)
    (h : Held c s t) (site : SearchSite c t) (prev : Untouched c.a (view s.mem) (view t.mem)) :
    ∃ u, SearchRun c t u ∧ At c s u (c.base+29) ∧
      Untouched c.a (view s.mem) (view u.mem) ∧ (view u.mem).read64 (c.frame+48) = word (offset c.a.q) := by
  obtain ⟨en,data,inside⟩ := env t h.frame h.live site (funext fun x => (prev x.val x.property).symm)
  have fits (j : Nat) (ok : j < c.a.q.lookup.geometry.count) :
      c.a.q.lookup.geometry.start + j * Conn.stride + 8 ≤ c.a.extent := by
    have lim := e.geometry.valid.inState
    unfold Conn.stride at lim ⊢
    omega
  obtain ⟨u,run,_,_,det⟩ := Conn.X86_64.equal.termination _ _ _ _ en
  obtain ⟨v,rv,_,post,output⟩ := Conn.X86_64.equal.reference _ _ _ _ en
  cases (det _ rv).symm
  obtain ⟨v,rv,pc,sp,status,reg⟩ := Conn.X86_64.equal.abi _ _ _ _ en
  cases (det _ rv).symm
  obtain ⟨v,rv,_,env'⟩ := Conn.X86_64.equal.effects _ _ _ _ en
  cases (det _ rv).symm
  obtain ⟨v,rv,away,_⟩ := Conn.X86_64.equal.memorySafety _ _ _ _ en
  cases (det _ rv).symm
  have keep : kept u = kept s := by
    apply Eq.trans _ h.keep
    simp only [VarintLength.X86_64.ambient,Prod.mk.injEq] at env'
    simp only [kept,ScoreMeshLeave.X86_64.saved,Prod.mk.injEq]
    exact ⟨⟨reg .rbx (by simp [Conn.X86_64.Preserved]),reg .rbp (by simp [Conn.X86_64.Preserved]),reg .r12 (by simp [Conn.X86_64.Preserved]),reg .r13 (by simp [Conn.X86_64.Preserved]),
      reg .r14 (by simp [Conn.X86_64.Preserved]),reg .r15 (by simp [Conn.X86_64.Preserved]),env'.1,env'.2.1,by rw [env'.2.2.1],env'.2.2.2.2⟩,
      by rw [env'.2.2.2.1]⟩
  have top : u.regs.rsp = c.frame := by rw [sp,site.stack]; simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  change peek u.mem t.regs.rdx = _ at output
  rw [site.output,readView,Conn.X86_64.result,site.request,site.state] at output
  have wh : t.mem.readSize .q c.a.input = c.a.q.lookup.handle := data.handle
  rw [wh] at output
  have value : (view u.mem).read64 (c.frame+48) = word (offset c.a.q) := by
    refine output.trans ?_
    unfold offset Lookup.result Conn.lookup
    dsimp only
    split <;> rename_i bound
    · have row := data.header _ (fits _ bound)
      change t.mem.readSize .q (c.a.state + word _) = _ at row
      simp only [word] at row ⊢
      simp only [row]
    · rfl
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
  exact ⟨u,⟨en,site,data,run⟩,⟨⟨status,frame,keep,saved⟩,pc.trans site.link,top⟩,prev.trans intact,value⟩

end Libp2p.OnDialFailed.X86_64
