import Models.PeerScoreX86_64Calls
import Proofs.PeerScoreX86_64Held
namespace Libp2p.PeerScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y v : Word}
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

structure Via (c : Call) (s t : Cpu) (ip : Word) : Prop extends Held c s t where
  ipAt : t.rip = ip
  stack : t.regs.rsp = c.frame-8

theorem Boundary.frameValue (e : Boundary rights c s) :
    c.frame.toNat = c.stack.toNat - 152 := by
  have space := e.space
  rw [Call.frame,BitVec.toNat_sub]
  change (2^64 - 152 + c.stack.toNat) % 2^64 = _
  omega

theorem Boundary.stackRange (e : Boundary rights c s) {i n : Nat} (bound : i + n ≤ 152) :
    (c.frame + word i).toNat + n ≤ 2^64 := by
  have space := e.space
  have value := e.frameValue
  change (c.frame + word i).toNat + n ≤ 2^64
  rw [BitVec.toNat_add,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega


theorem Boundary.slotAligned (e : Boundary rights c s) (k : Nat) (hi : k < 152) (a : k % 8 = 0) :
    (c.frame+word k).toNat % 8 = 0 := by
  have h := e.aligned
  have b := e.frameValue
  have space := e.space
  rw [BitVec.toNat_add,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k < 2^64 by omega),
    Nat.mod_eq_of_lt (show c.frame.toNat + k < 2^64 by omega)]
  omega

theorem Boundary.stateFree (e : Boundary rights c s) (loc : c.localWord x) (b : Word) (w : covers x 8 b) :
    ¬covers c.a.state c.a.extent b := fun a => e.stackApart _ (e.slot x loc _ w) (.inl a)

theorem Same.size (h : Same c s m) (e : Boundary rights c s) :
    (m.readSize .q c.a.state).toNat = c.a.extent := by
  have read : c.a.readable c.a.state 8 := by
    simpa [word] using e.geometry.headerRead (k:=0) (by decide)
  exact (congrArg BitVec.toNat (h.wordAt e read)).trans e.inputs.sizeWord

theorem wordExact (n : Nat) (small : n < 2^64) : (word n).toNat = n := by
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

theorem Same.headerValue (h : Same c s m) (e : Boundary rights c s) (off : Nat)
    (bound : off + 8 ≤ 2008) {x : Word}
    (val : s.mem.readSize .q (c.a.state + word off) = x) : m.readSize .q (c.a.state + word off) = x :=
  (h.wordAt e (e.geometry.headerRead bound)).trans val

theorem Same.peers (h : Same c s m) (e : Boundary rights c s) :
    (m.readSize .q (c.a.state + 1328)).toNat = c.a.peers := by
  have hs := e.geometry.stateRange
  have ht := e.geometry.peers.tableFits
  exact (congrArg BitVec.toNat (h.headerValue e 1328 (by decide) e.inputs.peers)).trans (wordExact _ (by omega))

theorem Same.peerCount (h : Same c s m) (e : Boundary rights c s) :
    (m.readSize .q (c.a.state + 1336)).toNat = c.a.q.entries.length := by
  have ht := e.geometry.peers.countBound
  unfold PeerAt.maxPeers at ht
  exact (congrArg BitVec.toNat (h.headerValue e 1336 (by decide) e.inputs.peerCount)).trans (wordExact _ (by omega))

theorem Same.topicCount (h : Same c s m) (e : Boundary rights c s) :
    (m.readSize .q (c.a.state + 1352)).toNat = c.a.q.topicCount := by
  have ht := e.geometry.topics.countBound
  unfold TopicAt.maxTopics at ht
  exact (congrArg BitVec.toNat (h.headerValue e 1352 (by decide) e.inputs.topicCount)).trans (wordExact _ (by omega))

theorem Same.table (h : Same c s m) (e : Boundary rights c s) :
    (m.readSize .q (c.a.state + 1344)).toNat = c.a.table := by
  have hs := e.geometry.stateRange
  have ht := e.geometry.topics.tableFits
  exact (congrArg BitVec.toNat (h.headerValue e 1344 (by decide) e.inputs.table)).trans (wordExact _ (by omega))

theorem Same.rows (h : Same c s m) (e : Boundary rights c s) :
    (m.readSize .q (c.a.state + 1360)).toNat = c.a.rows := by
  have hs := e.geometry.stateRange
  have ht := e.geometry.rows.tableFits
  exact (congrArg BitVec.toNat (h.headerValue e 1360 (by decide) e.inputs.rows)).trans (wordExact _ (by omega))

theorem Boundary.privateSlot (e : Boundary rights c s) :
    (c.frame-8).toNat + 8 ≤ 2^64 ∧ (c.frame-8).toNat % 16 = 8 := by
  have space := e.space
  have fv := e.frameValue
  have fa := e.aligned
  rw [BitVec.toNat_sub]
  change (2^64-8+c.frame.toNat) % 2^64 + 8 ≤ 2^64 ∧
    (2^64-8+c.frame.toNat) % 2^64 % 16 = 8
  omega

theorem Call.within (c : Call) (loc : c.localWord x) (b : Word)
    (w : covers x 8 b) : covers c.frame 152 b := by
  obtain ⟨j,h,a,rfl⟩ := loc
  obtain ⟨i,k,rfl⟩ := w
  exact ⟨j+i,by omega,by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem Linked.slotCanonical (lib : Linked rights c s) {k n : Nat} (fit : k+n ≤ 152) :
    ∀ i : Fin n, canonical (c.frame+word k + word i.val) = true := by
  intro i
  apply lib.stackCanonical
  refine ⟨8+k+i.val,by omega,?_⟩
  simp [word,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.sub_add_cancel]

theorem Linked.headerCanonical (lib : Linked rights c s) (e : Boundary rights c s)
    {k : Nat} (fit : k+8 ≤ 2008) :
    ∀ i : Fin 8, canonical (c.a.state+word k + word i.val) = true := by
  intro i
  have h := e.geometry.header
  simpa [word,BitVec.ofNat_add,BitVec.add_assoc] using lib.stateCanonical (k+i.val) (by omega)

theorem Linked.indexLoaded (lib : Linked rights c s) (h : Same c s m) :
    PeerIdx.X86_64.ImageLoaded c.peerIndex m := by
  unfold PeerIdx.X86_64.ImageLoaded
  rw [← lib.index]
  apply List.map_congr_left
  intro j hj
  exact congrArg UInt8.ofBitVec (h _ fun hz => lib.indexApart _ hz ⟨j,List.mem_range.mp hj,rfl⟩)

theorem Linked.parametersLoaded (lib : Linked rights c s) (h : Same c s m) :
    Params.X86_64.ImageLoaded c.params m := by
  unfold Params.X86_64.ImageLoaded
  rw [← lib.parameters]
  apply List.map_congr_left
  intro j hj
  exact congrArg UInt8.ofBitVec (h _ fun hz => lib.parametersApart _ hz ⟨j,List.mem_range.mp hj,rfl⟩)

theorem Linked.pairLoaded (lib : Linked rights c s) (h : Same c s m) :
    PeerTopicAt.X86_64.ImageLoaded c.cell m := by
  unfold PeerTopicAt.X86_64.ImageLoaded
  rw [← lib.pair]
  apply List.map_congr_left
  intro j hj
  exact congrArg UInt8.ofBitVec (h _ fun hz => lib.pairApart _ hz ⟨j,List.mem_range.mp hj,rfl⟩)

theorem Linked.ipLoaded (lib : Linked rights c s) (h : Same c s m) :
    IpCount.X86_64.ImageLoaded c.count m := by
  unfold IpCount.X86_64.ImageLoaded
  rw [← lib.ip]
  apply List.map_congr_left
  intro j hj
  exact congrArg UInt8.ofBitVec (h _ fun hz => lib.ipApart _ hz ⟨j,List.mem_range.mp hj,rfl⟩)


end Libp2p.PeerScore.X86_64
