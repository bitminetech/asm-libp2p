import Proofs.ConnCloseARM64Teardown
import Models.ConnCloseARM64Handle
import Proofs.ConnCloseARM64Blocks
import Proofs.ConnCloseARM64Branch0
import Proofs.ConnHandleARM64Equal

namespace Libp2p.ConnClose.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1100000
set_option linter.unusedSimpArgs false


private theorem spentRead (t : State) (x : Word) (n : Nat) (ok : t.mem.canRead x n = true) :
    (ConnHandle.ARM64.spent t 5).canRead x n = true := by
  have fold (xs : List ConnHandle.ARM64.StackWord) (m : Memory) (ok : m.canRead x n = true) :
      (xs.foldl (ConnHandle.ARM64.spill t) m).canRead x n = true := by
    induction xs generalizing m with
    | nil => exact ok
    | cons a xs ih => exact ih _ (PeerEvict.ARM64.writeWordReadable _ _ _ ok)
  exact fold _ _ ok

theorem carry {before : States c.a} (h : before (project c.a m)) (w : Untouched c.a m n) :
    before (project c.a n) := by
  have eq : project c.a n = project c.a m := funext fun x => w x.val x.property
  rw [eq]
  exact h

theorem invokeHandle (e : Boundary c s) (env : HandleEnvironment c s)
    (h : Held c s t) (site : MakehandleSite c t)
    (prev : marked c s (project c.a t.mem))
    (hdr : t.mem.read64 c.a.connection = closingWord c.a.q.header)
    (live : active c.a.q) :
    ∃ u, HandleRun c t u ∧ At c s u (c.base+112) ∧
      Untouched c.a t.mem u.mem ∧
      u.mem.read64 (c.frame+48) = c.a.q.send.handle := by
  obtain ⟨en,inside⟩ := env t h.frame h.live site prev
  have low : (closingWord c.a.q.header).setWidth 32 = c.a.q.header.setWidth 32 := by
    unfold closingWord
    rw [BitVec.setWidth_add _ _ (by decide),show ((7#64) <<< 32).setWidth 32 = 0#32 by decide,BitVec.add_zero]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight]
    simp [Nat.blt,show ¬32+j < 32 by omega, show 32+j < 64 by omega,hj,show j < 64 by omega]
  obtain ⟨u,run,_,_,det⟩ := ConnHandle.ARM64.equal.termination _ _ _ _ en
  obtain ⟨v,rv,_,post,output⟩ := ConnHandle.ARM64.equal.reference _ _ _ _ en
  cases (det _ rv).symm
  obtain ⟨v,rv,pc,sp,status,reg⟩ := ConnHandle.ARM64.equal.abi _ _ _ _ en
  cases (det _ rv).symm
  obtain ⟨v,rv,_,same⟩ := ConnHandle.ARM64.equal.effects _ _ _ _ en
  cases (det _ rv).symm
  obtain ⟨v,rv,away,perm,_⟩ := ConnHandle.ARM64.equal.memorySafety _ _ _ _ en
  cases (det _ rv).symm
  have control : retained u = retained t := by
    unfold retained ScoreMeshLeave.ARM64.retained
    rw [same]
  have vectors : u.vregs = t.vregs := by exact (congrArg State.vregs same : (ambient u).vregs = (ambient t).vregs)
  have keep : kept s u := by
    refine ⟨control.trans h.keep.1,fun j lo hi => (reg j (by omega)).trans (h.keep.2.1 j lo hi),?_⟩
    intro j ne0 ne1
    simpa only [State.readVReg128,vectors] using h.keep.2.2 j ne0 ne1
  change u.mem.read64 (t.readReg64 .x2) = _ at output
  rw [site.output] at output
  unfold ConnHandle.ARM64.result ConnHandle.ARM64.node at output
  rw [site.state] at output
  have value : u.mem.read64 (c.frame+48) = c.a.q.send.handle := by
    refine output.trans ?_
    change ConnHandle.expected c.a.q.pick ((t.mem.read64 c.a.connection).setWidth 32) = _
    rw [hdr,low,(e.geometry.notification live).2.2]
  let region := fun x => c.nested x ∨ covers (c.frame+48) 8 x
  have outside (x : Word) (no : ¬region x) :
      u.mem.cells x = t.mem.cells x := by
    apply away x (fun h => no (.inl (inside x h)))
    intro h
    apply no
    right
    rw [← site.output]
    exact h
  have unchanged (x : Word) (no : ¬region x) : u.mem.read8 x = t.mem.read8 x := by
    simp only [Memory.read8,outside x no]
  have onStack (x : Word) (h : region x) : c.stackBytes x :=
    h.elim nestedStack (e.slot _ ⟨48,by decide,by decide,by decide,rfl⟩ x)
  have intact : Untouched c.a t.mem u.mem :=
    fun x hx => unchanged x (fun bad => e.stackApart x (onStack x bad) hx)
  have saved : Slots c s u.mem := by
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
  have frame : Same c s u.mem := by
    refine ⟨fun x no => (outside x (sub x no)).trans (h.frame.cells x no),?_,?_⟩
    · intro x n ok
      rw [post]
      unfold ConnHandle.ARM64.finalMemory
      apply PeerEvict.ARM64.writeWordReadable
      exact spentRead t x n (h.frame.read _ _ ok)
    · intro x n ok
      rw [Memory.canWrite,allPerm_congr perm]
      exact h.frame.write _ _ ok
  exact ⟨u,⟨en,site,run⟩,⟨⟨status.trans h.live,frame,keep,saved⟩,pc.trans site.link,sp.trans site.stack⟩,
    intact,value⟩

end Libp2p.ConnClose.ARM64
