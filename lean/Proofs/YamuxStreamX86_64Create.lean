import Proofs.YamuxStreamX86_64Writes
namespace Libp2p.YamuxStream.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


theorem nested (h : MakeEntry b s q u) {y : Word} (inner : StreamNew.X86_64.scratch u y) :
    Region (link s-80) 80 y := by
  unfold StreamNew.X86_64.scratch StreamNew.X86_64.link StreamNew.X86_64.localBytes StreamNew.X86_64.frame at inner
  rw [h.1.sp] at inner
  rcases inner with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
  · exact ⟨j+8,by omega,by bv_omega⟩
  · exact ⟨j,by omega,by bv_omega⟩

theorem nestedChanges (h : MakeEntry b s q u) {y : Word} (hy : StreamNew.X86_64.owned u q.stream y) :
    Rest s q y := by
  rcases hy with localChange|data
  · exact .inl (nested h localChange)
  · change Region (ptr u) q.stream.extent y ∨ Region (out u) 8 y at data
    rw [h.1.state,h.2] at data
    exact .inr (.inr (.inr data))

theorem createdSame (h : MakeEntry b s q u) :
    Same s (StreamNew.X86_64.result (b-8208) u q.stream) (StreamNew.reference write (ptr s) (out s) q.stream s.mem) := by
  have old := creatingBefore b s q
  rw [← h.1.mem] at old
  have change : Stable (scratch s) u.mem
      (write (StreamNew.X86_64.prepared u q.stream) (StreamNew.X86_64.link u) (b-8208+88)) :=
    wrote (weaken (StreamNew.X86_64.pre3 u q.stream) (fun _ g => .inr (.inr (nested h (.inl g)))))
      (fun _ g => .inr (.inr (nested h (.inr g))))
  have matched := (old.move change).create (ptr s) q.stream
  have p : StreamNew.X86_64.ptr u = ptr s := h.1.state
  have o : StreamNew.X86_64.out u = out s := h.2
  rw [StreamNew.X86_64.result,p,o]
  exact matched

theorem createdReads (h : MakeEntry b s q u) (call : StreamNew.X86_64.Boundary r (b-8208) u q.stream) :
    read (StreamNew.X86_64.result (b-8208) u q.stream) (out s) = StreamNew.slot q.stream := by
  have value := StreamNew.X86_64.checkedValue (b-8208) u q.stream
  rw [← h.2]
  unfold StreamNew.X86_64.result StreamNew.reference
  split
  · exact value
  next nz =>
    let P := Region (ptr u) q.stream.extent
    have later : ∀ m, Stable P m (StreamNew.link write (ptr u) q.stream
        (StreamNew.populate write (ptr u) q.stream m)) := by
      intro m
      have row (j : Nat) (hj : j+8 ≤ 368) :
          ∀ y, Region (ptr u+StreamNew.slot q.stream+word j) 8 y → P y :=
        fun _ g => StreamNew.X86_64.rowWord call.valid nz u j hj g
      have own (j : Nat) (hj : j+8 ≤ 1680) :
          ∀ y, Region (ptr u+StreamNew.conn q.stream+word j) 8 y → P y := by
        rw [← StreamNew.X86_64.ownerAddr]
        have := StreamNew.ownerRange call.valid
        exact fun _ g => sub _ (StreamNew.X86_64.fixed call.valid (by omega)) g
      have soFar : Stable P m (StreamNew.populate write (ptr u) q.stream m) := by
        unfold StreamNew.populate
        simp only
        apply wrote _ (row 112 (by decide))
        apply wrote _ (row 120 (by decide))
        apply wrote _ (row 96 (by decide))
        apply wrote _ (row 88 (by decide))
        apply wrote _ (row 72 (by decide))
        apply wrote _ (row 64 (by decide))
        apply wrote _ (row 56 (by decide))
        apply wrote _ (row 24 (by decide))
        apply wrote _ (row 16 (by decide))
        apply wrote _ (row 8 (by decide))
        exact self _ _
      unfold StreamNew.link
      simp only
      have l := wrote soFar (v:=StreamNew.index q.stream) (own 1520 (by decide))
      have g := wrote l (v:=q.stream.count+1) (own 1528 (by decide))
      split
      · exact g
      next prev =>
        have hi : (StreamNew.previous q.stream).toNat+120+8 ≤ q.stream.extent := by
          have := StreamNew.previousRange call.valid prev; omega
        have loc : ptr u + word ((StreamNew.previous q.stream).toNat+120) =
            ptr u+StreamNew.previous q.stream+120 := by simp [word,BitVec.ofNat_add,BitVec.add_assoc]
        rw [← loc]
        exact wrote g (fun _ j => sub _ hi j)
    refine Eq.trans ?_ value
    exact (later _).read (fun _ atOut y => call.buffers _ y atOut)

theorem createdStack (h : MakeEntry b s q u) (j : Nat) (hj : j+8 ≤ 72)
    (st : Stable (StreamNew.X86_64.owned u q.stream) u.mem n) (e : Boundary r b s q) :
    read n (frame s+word j) = read (creating b s q) (frame s+word j) := by
  rw [←h.1.mem]
  apply st.read
  intro y hy
  have sep := e.stackApart y (.inl (sub j hj hy))
  rintro (g|g|g)
  · obtain ⟨l,hl,eq⟩ := nested h g
    obtain ⟨k,hk,rfl⟩ := hy
    unfold word link at eq; bv_omega
  · apply sep.1; rw [←h.1.state]; exact g
  · apply sep.2; rw [←h.2]; exact g

theorem makeRun (e : Boundary r b s q) (h : MakeEntry b s q u) (keep : Held s u) (call : StreamNew.X86_64.Boundary r (b-8208) u q.stream) :
    ∃ v, Piece r b s q u v .create ∧ Live s v (b+206) ∧
      v.mem = StreamNew.X86_64.result (b-8208) u q.stream ∧ Stable (Rest s q) (saved s) v.mem ∧
      (∀ j, j+8 ≤ 72 → read v.mem (frame s+word j) = read (creating b s q) (frame s+word j)) := by
  obtain ⟨v,run,abi,_,mem,foot⟩ := StreamNew.X86_64.verified call
  have st : Stable (StreamNew.X86_64.owned u q.stream) u.mem v.mem := foot
  have first := creatingRest b s q
  rw [←h.1.mem] at first
  refine ⟨v,⟨h.1.state,h.1.input,h.2,h.1.sp,call,run⟩,?_,mem,chain first (weaken st (fun _ g => nestedChanges h g)),fun j hj => createdStack h j hj st e⟩
  refine ⟨abi.2.1.trans h.1.ret,abi.2.2.2,?_,?_⟩
  · rw [abi.2.2.1,h.1.sp,link]; bv_omega
  · have g : Kept u v := abi.1
    unfold Held Kept at keep
    unfold Kept at g ⊢
    rcases g with ⟨a,b,c,d,f,g,i,j,k,l,m⟩
    simp only [a,b,c,d,f,g,i,j,k,l,m]
    exact keep

end Libp2p.YamuxStream.X86_64
