import Proofs.PeerScoreARM64Headers
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem rowsAt (e : Boundary c s) (h : Same c s m) (rows : List IpCount.Entry) (k : Nat)
    (len : k + rows.length = c.a.q.entries.length)
    (data : records s.mem.read64 s.mem.read32 c.a.state (c.a.peers+k*IpCount.stride) rows) :
    IpCount.ARM64.TableAt m c.a.state (c.a.peers+k*IpCount.stride) rows := by
  induction rows generalizing k with
  | nil => trivial
  | cons row rest ih =>
    simp only [List.length_cons] at len
    obtain ⟨one,more⟩ := data
    have b := (IpCount.record_bounds e.geometry.colocation (i:=k) (by omega)).2.2.1
    let p := c.a.state + word (c.a.peers+k*IpCount.stride)
    have rd (off n : Nat) (bound : off+n ≤ 120) : c.a.readable (p+word off) n := by
      exact .inl ⟨c.a.peers+k*IpCount.stride+off,by omega,by simp [p,word,BitVec.ofNat_add,BitVec.add_assoc]⟩
    have ph := rd 4 4 (by decide)
    have lo := rd 96 8 (by decide)
    have hi := rd 104 8 (by decide)
    have fa := rd 112 8 (by decide)
    refine ⟨?_,h.read _ _ (e.phase _ ph),h.canRead e lo,h.canRead e hi,h.canRead e fa,?_⟩
    · have a := h.phaseAt e ph
      have x := h.wordAt e lo
      have y := h.wordAt e hi
      have z := h.wordAt e fa
      change (⟨m.read32 (p+word 4),m.read64 (p+word 96),m.read64 (p+word 104),
        m.read64 (p+word 112)⟩ : IpCount.Entry) = row
      rw [a,x,y,z]
      exact one
    · rw [show c.a.peers+k*IpCount.stride+IpCount.stride =
          c.a.peers+(k+1)*IpCount.stride by simp [Nat.add_mul,Nat.add_assoc]]
      apply ih (k+1) (by omega)
      rw [Nat.add_mul,Nat.one_mul,← Nat.add_assoc]
      exact more

theorem ipBoundary (e : Boundary c s) (lib : Linked c s) (h : At c s t c.count)
    (state : t.readReg64 .x0 = c.a.state) (query : t.readReg64 .x1 = c.a.peer+96)
    (out : t.readReg64 .x2 = c.frame+104) (link : t.readReg64 .lr = c.base+440) :
    IpCount.ARM64.CallBoundary c.count t c.a.extent c.a.peers c.a.q.entries ∧
    IpCount.ARM64.readKey t = c.a.q.address := by
  have slot := c.localAt 104 (by decide) (by decide)
  have h1 := e.geometry.peerRead (k:=96) (n:=8) (by decide)
  have h2 := e.geometry.peerRead (k:=104) (n:=8) (by decide)
  have h3 := e.geometry.peerRead (k:=112) (n:=8) (by decide)
  have img : HasImage c.base t.mem := loaded e h.frame
  have ret := img ⟨110,by decide⟩
  have ex : c.a.readable (c.a.peer+96) 24 := e.geometry.peerRead (k:=96) (by decide)
  constructor
  · constructor
    · exact lib.ipLoaded h.frame
    · exact lib.ipRange
    · exact h.ipAt
    · exact h.live
    · rw [state]; exact e.geometry.colocation
    · rw [state]; exact rowsAt e h.frame _ 0 (Nat.zero_add _) e.inputs.entries
    · rw [state]; exact h.frame.headerValue e 1328 (by decide) e.inputs.peers
    · rw [state]; exact h.frame.headerValue e 1336 (by decide) e.inputs.peerCount
    · rw [state]; exact h.frame.canRead e (e.geometry.headerRead (k:=1328) (by decide))
    · rw [state]; exact h.frame.canRead e (e.geometry.headerRead (k:=1336) (by decide))
    · rw [query]; exact h.frame.canRead e h1
    · rw [query,BitVec.add_assoc]; exact h.frame.canRead e h2
    · rw [query,BitVec.add_assoc]; exact h.frame.canRead e h3
    · rw [out]; exact h.frame.write _ _ (e.writes _ (.inl slot))
    · rw [out]
      intro i j k eq
      exact lib.ipApart _ (.inl (e.slot _ slot _ ⟨k.val,k.isLt,rfl⟩))
        ⟨4*i.val+j.val,by omega,by rw [word,BitVec.ofNat_add,← BitVec.add_assoc];exact eq.symm⟩
    · rw [state,out]
      rintro k ⟨i,eq⟩
      exact e.stateFree slot _ ⟨k.val,k.isLt,rfl⟩ ⟨i.val,i.isLt,eq⟩
    · rw [query,out]
      rintro k ⟨i,eq⟩
      exact e.free ex _ ⟨i.val,i.isLt,eq⟩ (.inl (e.slot _ slot _ ⟨k.val,k.isLt,rfl⟩))
    · rw [out,link]
      rintro k ⟨i,eq⟩
      apply (e.apart _ (.inl (e.slot _ slot _ ⟨k.val,k.isLt,rfl⟩))).1
      exact ⟨440+i.val,by omega,by rw [word,BitVec.ofNat_add,← BitVec.add_assoc];exact eq⟩
    · rw [link]; exact fun i eq => lib.ipReturn ⟨4*i.val,by omega,eq⟩
    · rw [link]; exact ret.2.1
    · rw [link]; exact ret.1
    · rw [state];exact e.geometry.stateAligned
    · rw [query]; exact (e.geometry.spanRead ex).1
    · rw [out]; exact e.stackRange (i:=104) (n:=8) (by decide)
    · rw [h.stack];exact e.aligned
    · rw [query,Args.peer,BitVec.add_assoc]
      have a := e.geometry.stateAligned
      obtain ⟨fit,al⟩ := e.geometry.peerSlot
      have rg := e.geometry.stateRange
      change (c.a.state+(word _ + word 96)).toNat % 8 = 0
      rw [word,← BitVec.ofNat_add,BitVec.toNat_add,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show PeerAt.slotOffset c.a.peers c.a.index + 96 < 2^64 by omega),
        Nat.mod_eq_of_lt (show c.a.state.toNat+(PeerAt.slotOffset c.a.peers c.a.index+96) < 2^64 by omega)]
      omega
    · rw [out];exact e.slotAligned 104 (by decide) (by decide)
  · rw [IpCount.ARM64.readKey,query]
    simp only [BitVec.add_assoc]
    change (⟨t.mem.read64 (c.a.peer+word 96),t.mem.read64 (c.a.peer+word 104),
      t.mem.read64 (c.a.peer+word 112)⟩ : IpCount.Key) = _
    rw [h.frame.wordAt e h1,h.frame.wordAt e h2,h.frame.wordAt e h3]
    exact e.inputs.address

end Libp2p.PeerScore.ARM64
