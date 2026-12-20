import Models.PeerScoreARM64Calls
import Proofs.PeerScoreARM64Held
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem Boundary.frameValue (e : Boundary c s) :
    c.frame.toNat = c.stack.toNat - 160 := by
  have space := e.space
  rw [Call.frame,BitVec.toNat_sub]
  change (2^64 - 160 + c.stack.toNat) % 2^64 = _
  omega

theorem Boundary.stackRange (e : Boundary c s) {i n : Nat} (bound : i + n ≤ 160) :
    (c.frame + word i).toNat + n ≤ 2^64 := by
  have space := e.space
  have value := e.frameValue
  change (c.frame + word i).toNat + n ≤ 2^64
  rw [BitVec.toNat_add,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega


theorem Boundary.slotAligned (e : Boundary c s) (k : Nat) (hi : k < 160) (a : k % 8 = 0) :
    (c.frame+word k).toNat % 8 = 0 := by
  have h := e.aligned
  have b := e.frameValue
  have space := e.space
  rw [BitVec.toNat_add,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k < 2^64 by omega),
    Nat.mod_eq_of_lt (show c.frame.toNat + k < 2^64 by omega)]
  omega

theorem Boundary.stateFree (e : Boundary c s) (loc : c.localWord x) (b : Word) (w : covers x 8 b) :
    ¬covers c.a.state c.a.extent b := fun a => e.stackApart _ (e.slot x loc _ w) (.inl a)

theorem Same.readState (h : Same c s m) (e : Boundary c s) :
    ∀ i < c.a.extent, m.canRead (c.a.state + word i) 1 = true :=
  fun i hi => h.read _ _ (e.byteReads _ (.inr (.inl ⟨i,hi,rfl⟩)))

theorem Same.size (h : Same c s m) (e : Boundary c s) :
    (m.read64 c.a.state).toNat = c.a.extent := by
  have read : c.a.readable c.a.state 8 := by
    simpa [word] using e.geometry.headerRead (k:=0) (by decide)
  exact (congrArg BitVec.toNat (h.wordAt e read)).trans e.inputs.sizeWord

theorem wordExact (n : Nat) (small : n < 2^64) : (word n).toNat = n := by
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

theorem Same.headerValue (h : Same c s m) (e : Boundary c s) (off : Nat)
    (bound : off + 8 ≤ 2008) {x : Word}
    (val : s.mem.read64 (c.a.state + word off) = x) : m.read64 (c.a.state + word off) = x :=
  (h.wordAt e (e.geometry.headerRead bound)).trans val

theorem Same.peers (h : Same c s m) (e : Boundary c s) :
    (m.read64 (c.a.state + 1328)).toNat = c.a.peers := by
  have hs := e.geometry.stateRange
  have ht := e.geometry.peers.tableFits
  exact (congrArg BitVec.toNat (h.headerValue e 1328 (by decide) e.inputs.peers)).trans (wordExact _ (by omega))

theorem Same.peerCount (h : Same c s m) (e : Boundary c s) :
    (m.read64 (c.a.state + 1336)).toNat = c.a.q.entries.length := by
  have ht := e.geometry.peers.countBound
  unfold PeerAt.maxPeers at ht
  exact (congrArg BitVec.toNat (h.headerValue e 1336 (by decide) e.inputs.peerCount)).trans (wordExact _ (by omega))

theorem Same.topicCount (h : Same c s m) (e : Boundary c s) :
    (m.read64 (c.a.state + 1352)).toNat = c.a.q.topicCount := by
  have ht := e.geometry.topics.countBound
  unfold TopicAt.maxTopics at ht
  exact (congrArg BitVec.toNat (h.headerValue e 1352 (by decide) e.inputs.topicCount)).trans (wordExact _ (by omega))

theorem Same.table (h : Same c s m) (e : Boundary c s) :
    (m.read64 (c.a.state + 1344)).toNat = c.a.table := by
  have hs := e.geometry.stateRange
  have ht := e.geometry.topics.tableFits
  exact (congrArg BitVec.toNat (h.headerValue e 1344 (by decide) e.inputs.table)).trans (wordExact _ (by omega))

theorem Same.rows (h : Same c s m) (e : Boundary c s) :
    (m.read64 (c.a.state + 1360)).toNat = c.a.rows := by
  have hs := e.geometry.stateRange
  have ht := e.geometry.rows.tableFits
  exact (congrArg BitVec.toNat (h.headerValue e 1360 (by decide) e.inputs.rows)).trans (wordExact _ (by omega))

theorem indexTransport {base : Word} {m n : Memory} (image : PeerIdx.ARM64.HasImage base m)
    (equal : ∀ j : Fin (4 * PeerIdx.ARM64.words.length),
      n.cells (base + BitVec.ofNat 64 j.val) = m.cells (base + BitVec.ofNat 64 j.val)) :
    PeerIdx.ARM64.HasImage base n := by
  intro i
  obtain ⟨alignment, execute, bytes⟩ := image i
  have cell (j : Fin 4) :
      n.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) =
      m.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using equal ⟨4 * i.val + j.val, by omega⟩
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change n.cells (_ + 0#64) = m.cells (_ + 0#64) at h0
  change n.cells (_ + 1#64) = m.cells (_ + 1#64) at h1
  change n.cells (_ + 2#64) = m.cells (_ + 2#64) at h2
  change n.cells (_ + 3#64) = m.cells (_ + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨alignment,
    by simpa [Memory.canExec, Memory.allPerm, Memory.perm, Memory.rawPerm, BitVec.add_assoc, h0, h1, h2, h3] using execute,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using bytes⟩





theorem Linked.indexLoaded (lib : Linked c s) (h : Same c s m) :
    PeerIdx.ARM64.HasImage c.peerIndex m :=
  indexTransport lib.index (fun i => h.cells _ (fun w => lib.indexApart _ w ⟨i.val,i.isLt,rfl⟩))

theorem parametersTransport {base : Word} {m n : Memory} (image : Params.ARM64.HasImage base m)
    (equal : ∀ j : Fin (4 * Params.ARM64.words.length),
      n.cells (base + BitVec.ofNat 64 j.val) = m.cells (base + BitVec.ofNat 64 j.val)) :
    Params.ARM64.HasImage base n := by
  intro i
  obtain ⟨alignment, execute, bytes⟩ := image i
  have cell (j : Fin 4) :
      n.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) =
      m.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using equal ⟨4 * i.val + j.val, by omega⟩
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change n.cells (_ + 0#64) = m.cells (_ + 0#64) at h0
  change n.cells (_ + 1#64) = m.cells (_ + 1#64) at h1
  change n.cells (_ + 2#64) = m.cells (_ + 2#64) at h2
  change n.cells (_ + 3#64) = m.cells (_ + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨alignment,
    by simpa [Memory.canExec, Memory.allPerm, Memory.perm, Memory.rawPerm, BitVec.add_assoc, h0, h1, h2, h3] using execute,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using bytes⟩





theorem Linked.parametersLoaded (lib : Linked c s) (h : Same c s m) :
    Params.ARM64.HasImage c.params m :=
  parametersTransport lib.parameters (fun i => h.cells _ (fun w => lib.parametersApart _ w ⟨i.val,i.isLt,rfl⟩))

theorem pairTransport {base : Word} {m n : Memory} (image : PeerTopicAt.ARM64.HasImage base m)
    (equal : ∀ j : Fin (4 * PeerTopicAt.ARM64.words.length),
      n.cells (base + BitVec.ofNat 64 j.val) = m.cells (base + BitVec.ofNat 64 j.val)) :
    PeerTopicAt.ARM64.HasImage base n := by
  intro i
  obtain ⟨alignment, execute, bytes⟩ := image i
  have cell (j : Fin 4) :
      n.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) =
      m.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using equal ⟨4 * i.val + j.val, by omega⟩
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change n.cells (_ + 0#64) = m.cells (_ + 0#64) at h0
  change n.cells (_ + 1#64) = m.cells (_ + 1#64) at h1
  change n.cells (_ + 2#64) = m.cells (_ + 2#64) at h2
  change n.cells (_ + 3#64) = m.cells (_ + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨alignment,
    by simpa [Memory.canExec, Memory.allPerm, Memory.perm, Memory.rawPerm, BitVec.add_assoc, h0, h1, h2, h3] using execute,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using bytes⟩





theorem Linked.pairLoaded (lib : Linked c s) (h : Same c s m) :
    PeerTopicAt.ARM64.HasImage c.cell m :=
  pairTransport lib.pair (fun i => h.cells _ (fun w => lib.pairApart _ w ⟨i.val,i.isLt,rfl⟩))

theorem ipTransport {base : Word} {m n : Memory} (image : IpCount.ARM64.HasImage base m)
    (equal : ∀ j : Fin (4 * IpCount.ARM64.words.length),
      n.cells (base + BitVec.ofNat 64 j.val) = m.cells (base + BitVec.ofNat 64 j.val)) :
    IpCount.ARM64.HasImage base n := by
  intro i
  obtain ⟨alignment, execute, bytes⟩ := image i
  have cell (j : Fin 4) :
      n.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) =
      m.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using equal ⟨4 * i.val + j.val, by omega⟩
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change n.cells (_ + 0#64) = m.cells (_ + 0#64) at h0
  change n.cells (_ + 1#64) = m.cells (_ + 1#64) at h1
  change n.cells (_ + 2#64) = m.cells (_ + 2#64) at h2
  change n.cells (_ + 3#64) = m.cells (_ + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨alignment,
    by simpa [Memory.canExec, Memory.allPerm, Memory.perm, Memory.rawPerm, BitVec.add_assoc, h0, h1, h2, h3] using execute,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using bytes⟩





theorem Linked.ipLoaded (lib : Linked c s) (h : Same c s m) :
    IpCount.ARM64.HasImage c.count m :=
  ipTransport lib.ip (fun i => h.cells _ (fun w => lib.ipApart _ w ⟨i.val,i.isLt,rfl⟩))


end Libp2p.PeerScore.ARM64
