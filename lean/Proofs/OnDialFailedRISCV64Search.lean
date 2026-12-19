import Proofs.OnDialFailedRISCV64Invoke0
import Models.OnDialFailedRISCV64Search
import Proofs.OnDialFailedRISCV64Blocks
import Proofs.OnDialFailedRISCV64Branch0
import Proofs.ConnRISCV64Equal
noncomputable section

namespace Libp2p.OnDialFailed.RISCV64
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

theorem invokeSearch (e : Boundary c p s) (env : SearchEnvironment c p s)
    (h : Held c p s t) (site : SearchSite c t) (prev : Untouched c.a (view p s) (view p t)) :
    ∃ u, SearchRun c p t u ∧ At c p s u (c.base+28) ∧
      Untouched c.a (view p s) (view p u) ∧ (view p u).read64 (c.frame+48) = word (offset c.a.q) := by
  obtain ⟨en,data,inside⟩ := env t h.stable h.frame site (funext fun x => (prev x.val x.property).symm)
  have fits (j : Nat) (ok : j < c.a.q.lookup.geometry.count) :
      c.a.q.lookup.geometry.start + j * Conn.stride + 8 ≤ c.a.extent := by
    have lim := e.geometry.valid.inState
    unfold Conn.stride at lim ⊢
    omega
  obtain ⟨u,run,pc,det⟩ := Conn.RISCV64.equal.termination _ _ _ en
  obtain ⟨v,rv,_,_,sp,_⟩ := Conn.RISCV64.equal.abi _ _ _ en
  cases (det _ rv).symm
  obtain ⟨v,rv,_,st,output,away⟩ := Conn.RISCV64.equal.disclosure _ _ _ en
  cases (det _ rv).symm
  have pass : Stable p t u := by
    refine ⟨fun r hr _ _ => st.registers r (by cases r <;> first | rfl | contradiction),
      st.tags,st.effects,st.cycles,st.choices,st.ordinary,?_⟩
    rw [st.registers .fcsr rfl,st.registers .mstatus rfl]
    exact .same _ _
  change loadWord p u (c.frame+48) = word (Conn.lookup c.a.q.lookup.geometry
    (fun n => loadWord p t (c.a.state + word n)) (loadWord p t c.a.input)) at output
  rw [readView,data.handle] at output
  have value : (view p u).read64 (c.frame+48) = word (offset c.a.q) := by
    refine output.trans ?_
    unfold offset Lookup.result Conn.lookup
    dsimp only
    split <;> rename_i bound
    · have row := data.header _ (fits _ bound)
      skip
      simp only [word] at row ⊢
      simp only [row]
    · rfl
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
  exact ⟨u,⟨en,site,data,run⟩,⟨⟨chainStable h.stable pass,frame,saved⟩,pc,sp⟩,prev.trans intact,value⟩

end Libp2p.OnDialFailed.RISCV64
