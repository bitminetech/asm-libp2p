import Proofs.YamuxStreamARM64Writes
namespace Libp2p.YamuxStream.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

theorem createdStable (call : StreamNew.ARM64.CallBoundary (b-8048) u q.stream) :
    Stable (StreamNew.ARM64.owned u q.stream) u.mem (StreamNew.ARM64.result u q.stream) := by
  obtain ⟨x,_,d,mem⟩ := StreamNew.ARM64.lookup call
  obtain ⟨y,_,live,eq,args⟩ := StreamNew.ARM64.selectSlot call d mem
  obtain ⟨_,v,_,_,_,done,delta⟩ := StreamNew.ARM64.finish call live eq args
  rw [← done]
  exact StreamNew.ARM64.allChanges delta

theorem nested (h : MakeEntry b s q u) {y : Word} (inner : StreamNew.ARM64.scratch u y) :
    Contains (frame s-80) 80 y := by
  unfold StreamNew.ARM64.scratch StreamNew.ARM64.localBytes StreamNew.ARM64.frame at inner
  rw [h.1.sp] at inner
  exact inner

theorem nestedChanges (h : MakeEntry b s q u) {y : Word} (hy : StreamNew.ARM64.owned u q.stream y) :
    Rest s q y := by
  rcases hy with localChange|data
  · exact .inl (nested h localChange)
  · change Contains (ptr u) q.stream.extent y ∨ Contains (out u) 8 y at data
    rw [h.1.state,h.2] at data
    exact .inr (.inr data)

theorem createdSame (h : MakeEntry b s q u) :
    Same s (StreamNew.ARM64.result u q.stream) (StreamNew.reference Memory.write64 (ptr s) (out s) q.stream s.mem) := by
  have old := creatingBefore s q
  rw [← h.1.mem] at old
  have change : Stable (scratch s) u.mem (StreamNew.ARM64.prepared u q.stream) :=
    widen (StreamNew.ARM64.setupAll u q.stream) (fun _ g => .inr (nested h g))
  have matched := (old.move change).create (ptr s) q.stream
  have p : StreamNew.ARM64.ptr u = ptr s := h.1.state
  have o : StreamNew.ARM64.out u = out s := h.2
  rw [StreamNew.ARM64.result,p,o]
  exact matched

theorem createdReads (h : MakeEntry b s q u) (call : StreamNew.ARM64.CallBoundary (b-8048) u q.stream) :
    Memory.read64 (StreamNew.ARM64.result u q.stream) (out s) = StreamNew.slot q.stream := by
  have value := StreamNew.ARM64.checkedValue u q.stream
  rw [← h.2]
  unfold StreamNew.ARM64.result StreamNew.reference
  split
  · exact value
  next nz =>
    let P := Contains (ptr u) q.stream.extent
    have later : ∀ m, Stable P m (StreamNew.link Memory.write64 (ptr u) q.stream
        (StreamNew.populate Memory.write64 (ptr u) q.stream m)) := by
      intro m
      have row (j : Nat) (hj : j+8 ≤ 368) :
          ∀ y, Contains (ptr u+StreamNew.slot q.stream+word j) 8 y → P y :=
        fun _ g => StreamNew.ARM64.rowWord call.valid nz u j hj g
      have own (j : Nat) (hj : j+8 ≤ 1680) :
          ∀ y, Contains (ptr u+StreamNew.conn q.stream+word j) 8 y → P y := by
        rw [← StreamNew.ARM64.ownerAddr]
        have := StreamNew.ownerRange call.valid
        exact fun _ g => subrange _ (StreamNew.ARM64.fixed call.valid (by omega)) g
      have soFar : Stable P m (StreamNew.populate Memory.write64 (ptr u) q.stream m) := by
        unfold StreamNew.populate
        simp only
        apply PeerEvict.ARM64.Stable.word _ (row 112 (by decide))
        apply PeerEvict.ARM64.Stable.word _ (row 120 (by decide))
        apply PeerEvict.ARM64.Stable.word _ (row 96 (by decide))
        apply PeerEvict.ARM64.Stable.word _ (row 88 (by decide))
        apply PeerEvict.ARM64.Stable.word _ (row 72 (by decide))
        apply PeerEvict.ARM64.Stable.word _ (row 64 (by decide))
        apply PeerEvict.ARM64.Stable.word _ (row 56 (by decide))
        apply PeerEvict.ARM64.Stable.word _ (row 24 (by decide))
        apply PeerEvict.ARM64.Stable.word _ (row 16 (by decide))
        apply PeerEvict.ARM64.Stable.word _ (row 8 (by decide))
        exact Stable.refl _ _
      unfold StreamNew.link
      simp only
      have l := PeerEvict.ARM64.Stable.word soFar (v:=StreamNew.index q.stream) (own 1520 (by decide))
      have g := PeerEvict.ARM64.Stable.word l (v:=q.stream.count+1) (own 1528 (by decide))
      split
      · exact g
      next prev =>
        have hi : (StreamNew.previous q.stream).toNat+120+8 ≤ q.stream.extent := by
          have := StreamNew.previousRange call.valid prev; omega
        have loc : ptr u + word ((StreamNew.previous q.stream).toNat+120) =
            ptr u+StreamNew.previous q.stream+120 := by simp [word,BitVec.ofNat_add,BitVec.add_assoc]
        rw [← loc]
        exact PeerEvict.ARM64.Stable.word g (fun _ j => subrange _ hi j)
    refine Eq.trans ?_ value
    exact (later _).read64 (fun j hj y => call.buffers _ y ⟨⟨j,hj⟩,rfl⟩)

theorem createdStack (h : MakeEntry b s q u) (j : Nat) (hj : j+8 ≤ 80)
    (st : Stable (StreamNew.ARM64.owned u q.stream) u.mem n) (e : CallBoundary b s q) :
    Memory.read64 n (frame s+word j) = Memory.read64 (creating s q) (frame s+word j) := by
  rw [←h.1.mem]
  apply st.read64
  intro k hk
  have sep := e.stackApart _ (.inl (frameWord s j hj ⟨⟨k,hk⟩,rfl⟩))
  rintro (g|g|g)
  · obtain ⟨⟨l,hl⟩,eq⟩ := nested h g
    change frame s+word j+word k = frame s-80+word l at eq
    unfold word at eq; bv_omega
  · apply sep.1; rw [←h.1.state]; exact g
  · apply sep.2; rw [←h.2]; exact g

theorem makeRun (e : CallBoundary b s q) (h : MakeEntry b s q u) (keep : Held s u) (call : StreamNew.ARM64.CallBoundary (b-8048) u q.stream) :
    ∃ v, Piece b s q u v .create ∧ Live s v (b+172) ∧
      v.mem = StreamNew.ARM64.result u q.stream ∧ Stable (Rest s q) (saved s) v.mem ∧
      (∀ j, j+8 ≤ 80 → Memory.read64 v.mem (frame s+word j) = Memory.read64 (creating s q) (frame s+word j)) := by
  obtain ⟨v,run,abi,_,mem,foot⟩ := StreamNew.ARM64.verified call
  have st : Stable (StreamNew.ARM64.owned u q.stream) u.mem v.mem := by rw [mem]; exact createdStable call
  have first := creatingRest s q
  rw [←h.1.mem] at first
  refine ⟨v,⟨h.1.state,h.1.input,h.2,h.1.sp,call,run⟩,?_,mem,thenWrite first (widen st (fun _ g => nestedChanges h g)),fun j hj => createdStack h j hj st e⟩
  exact ⟨abi.1.trans h.1.ret,(congrArg State.status abi.2.1).trans h.1.running,
    (congrArg State.sp abi.2.1).trans h.1.sp,(abi.2.2 29 (by decide)).trans keep.1,
    abi.2.1.trans keep.2.1,fun j hj x y z => (abi.2.2 j hj).trans (keep.2.2 j hj x y z)⟩

end Libp2p.YamuxStream.ARM64
