import Proofs.OnDisconnectARM64Invoke0
import Models.OnDisconnectARM64Search
import Proofs.OnDisconnectARM64Blocks
import Proofs.OnDisconnectARM64Branch0
import Proofs.PeerARM64Equal

namespace Libp2p.OnDisconnect.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1100000
set_option linter.unusedSimpArgs false


private theorem spentRead (t : State) (x : Word) (n : Nat) (ok : t.mem.canRead x n = true) :
    (Peer.ARM64.spent t 7).canRead x n = true := by
  have fold (xs : List Peer.ARM64.StackWord) (m : Memory) (ok : m.canRead x n = true) :
      (xs.foldl (Peer.ARM64.spill t) m).canRead x n = true := by
    induction xs generalizing m with
    | nil => exact ok
    | cons a xs ih => exact ih _ (PeerEvict.ARM64.writeWordReadable _ _ _ ok)
  exact fold _ _ ok

theorem carry {before : States c.a} (h : before (project c.a m)) (w : Untouched c.a m n) :
    before (project c.a n) := by
  have eq : project c.a n = project c.a m := funext fun x => w x.val x.property
  rw [eq]
  exact h

theorem invokeSearch (e : Boundary c s) (env : SearchEnvironment c s)
    (h : Held c s t) (site : SearchSite c t) (prev : Untouched c.a s.mem t.mem) :
    ∃ u, SearchRun c t u ∧ At c s u (c.base+32) ∧
      Untouched c.a s.mem u.mem ∧ u.mem.read64 (c.frame+48) = word (lookup c.a.q) := by
  obtain ⟨en,data,inside⟩ := env t h.frame h.live site (funext fun x => (prev x.val x.property).symm)
  have fits (j : Nat) (ok : j < c.a.q.peers.count) :
      c.a.q.peers.start + j * Peer.stride + 8 ≤ c.a.extent := by
    have lim := e.geometry.peers.inState
    unfold Peer.stride at lim ⊢
    omega
  obtain ⟨u,run,_,_,det⟩ := Peer.ARM64.equal.termination _ _ _ _ en
  obtain ⟨v,rv,_,post,output⟩ := Peer.ARM64.equal.reference _ _ _ _ en
  cases (det _ rv).symm
  obtain ⟨v,rv,pc,sp,status,reg⟩ := Peer.ARM64.equal.abi _ _ _ _ en
  cases (det _ rv).symm
  obtain ⟨v,rv,_,same⟩ := Peer.ARM64.equal.effects _ _ _ _ en
  cases (det _ rv).symm
  obtain ⟨v,rv,away,perm,_⟩ := Peer.ARM64.equal.memorySafety _ _ _ _ en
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
  unfold Peer.ARM64.result Peer.ARM64.handle Peer.ARM64.input Peer.ARM64.headerAt Peer.ARM64.node at output
  rw [site.request,site.state,data.handle] at output
  have value : u.mem.read64 (c.frame+48) = word (lookup c.a.q) := by
    refine output.trans ?_
    unfold lookup Peer.lookup
    dsimp only
    split <;> rename_i bound
    · have row := data.header _ (fits _ bound)
      simp only [word] at row ⊢
      simp only [row]
    · rfl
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
      unfold Peer.ARM64.finalMemory
      apply PeerEvict.ARM64.writeWordReadable
      apply PeerEvict.ARM64.writeWordReadable
      exact spentRead t x n (h.frame.read _ _ ok)
    · intro x n ok
      rw [Memory.canWrite,allPerm_congr perm]
      exact h.frame.write _ _ ok
  exact ⟨u,⟨en,site,data,run⟩,⟨⟨status.trans h.live,frame,keep,saved⟩,pc.trans site.link,sp.trans site.stack⟩,
    prev.trans intact,value⟩

end Libp2p.OnDisconnect.ARM64
