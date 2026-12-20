import Proofs.PeerScoreX86_64Headers
namespace Libp2p.PeerScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y v : Word}
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

theorem rowsAt (e : Boundary rights c s) (h : Same c s m) (rows : List IpCount.Entry) (k : Nat)
    (len : k + rows.length = c.a.q.entries.length)
    (data : records (read s.mem) (phase s.mem) c.a.state (c.a.peers+k*IpCount.stride) rows) :
    IpCount.X86_64.TableAt (ipRights rights) m c.a.state (c.a.peers+k*IpCount.stride) rows := by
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
    refine ⟨?_,e.phaseRead _ ph,e.reads _ (.inr (.inl lo)),e.reads _ (.inr (.inl hi)),e.reads _ (.inr (.inl fa)),?_⟩
    · have a := h.phaseAt e ph
      have x := h.wordAt e lo
      have y := h.wordAt e hi
      have z := h.wordAt e fa
      change (⟨phase m (p+word 4),read m (p+word 96),read m (p+word 104),
        read m (p+word 112)⟩ : IpCount.Entry) = row
      rw [a,x,y,z]
      exact one
    · rw [show c.a.peers+k*IpCount.stride+IpCount.stride =
          c.a.peers+(k+1)*IpCount.stride by simp [Nat.add_mul,Nat.add_assoc]]
      apply ih (k+1) (by omega)
      rw [Nat.add_mul,Nat.one_mul,← Nat.add_assoc]
      exact more

theorem ipBoundary (e : Boundary rights c s) (lib : Linked rights c s) (h : Via c s t c.count)
    (state : t.regs.rdi = c.a.state) (query : t.regs.rsi = c.a.peer+96)
    (out : t.regs.rdx = c.frame+40) (link : t.mem.readSize .q t.regs.rsp = c.base+631) :
    IpCount.X86_64.Boundary (ipRights rights) c.count t c.a.extent c.a.peers c.a.q.entries ∧
    IpCount.X86_64.readKey t = c.a.q.address := by
  have slot := c.localAt 40 (by decide) (by decide)
  have h1 := e.geometry.peerRead (k:=96) (n:=8) (by decide)
  have h2 := e.geometry.peerRead (k:=104) (n:=8) (by decide)
  have h3 := e.geometry.peerRead (k:=112) (n:=8) (by decide)
  have ex : c.a.readable (c.a.peer+96) 24 := e.geometry.peerRead (k:=96) (by decide)
  constructor
  · constructor
    · rw [state]; exact e.geometry.colocation
    · exact lib.ipLoaded h.frame
    · exact h.ipAt
    · exact h.live
    · exact lib.ipCode
    · exact lib.ipBranches
    · exact lib.ipRange
    · rw [query]; exact (e.geometry.spanRead ex).1
    · rw [out]; exact e.stackRange (i:=40) (n:=8) (by decide)
    · rw [h.stack];exact e.privateSlot.1
    · rw [query,Args.peer,BitVec.add_assoc]
      have a := e.geometry.stateAligned
      obtain ⟨fit,al⟩ := e.geometry.peerSlot
      have rg := e.geometry.stateRange
      change (c.a.state+(word _ + word 96)).toNat % 8 = 0
      rw [word,← BitVec.ofNat_add,BitVec.toNat_add,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show PeerAt.slotOffset c.a.peers c.a.index + 96 < 2^64 by omega),
        Nat.mod_eq_of_lt (show c.a.state.toNat+(PeerAt.slotOffset c.a.peers c.a.index+96) < 2^64 by omega)]
      omega
    · rw [out];exact e.slotAligned 40 (by decide) (by decide)
    · rw [h.stack];exact e.privateSlot.2
    · rw [state]; exact h.frame.headerValue e 1328 (by decide) e.inputs.peers
    · rw [state]; exact h.frame.headerValue e 1336 (by decide) e.inputs.peerCount
    · rw [state]; exact e.reads _ (.inr (.inl (e.geometry.headerRead (k:=1328) (by decide))))
    · rw [state]; exact e.reads _ (.inr (.inl (e.geometry.headerRead (k:=1336) (by decide))))
    · rw [query]; exact e.reads _ (.inr (.inl h1))
    · rw [query,BitVec.add_assoc]; exact e.reads _ (.inr (.inl h2))
    · rw [query,BitVec.add_assoc]; exact e.reads _ (.inr (.inl h3))
    · rw [h.stack]; exact e.linkRead
    · rw [out]; exact e.writes _ (.inl slot)
    · rw [state]; exact rowsAt e h.frame _ 0 (Nat.zero_add _) e.inputs.entries
    · rw [link]; exact e.countRet
    · rw [link]
      have bound : ∀ j ∈ IpCount.X86_64.offsets, j < IpCount.X86_64.image.length := by decide
      exact fun j hj eq => lib.ipReturn ⟨j,bound j hj,eq.symm⟩
    · rw [state,out,query,h.stack]
      intro a ha
      have own : c.owned a := .inl (e.slot _ slot _ ha)
      exact ⟨lib.ipApart _ own,e.stateFree slot _ ha,fun hb => e.free ex _ hb own,
        e.splitStack _ (c.within slot _ ha)⟩
  · rw [IpCount.X86_64.readKey,query]
    simp only [BitVec.add_assoc]
    change (⟨read t.mem (c.a.peer+word 96),read t.mem (c.a.peer+word 104),
      read t.mem (c.a.peer+word 112)⟩ : IpCount.Key) = _
    rw [h.frame.wordAt e h1,h.frame.wordAt e h2,h.frame.wordAt e h3]
    exact e.inputs.address

end Libp2p.PeerScore.X86_64
