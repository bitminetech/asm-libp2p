import Proofs.GSSendSubARM64Segments
import Proofs.GSSendSubWords
import Proofs.GSRpcARM64Equal
import Proofs.GSPushARM64Equal

namespace Libp2p.GSSendSub.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem image_transport {base : Word} {m n : Memory} (image : HasImage base m)
    (equal : ∀ j : Fin (4 * words.length),
      n.cells (base + BitVec.ofNat 64 j.val) = m.cells (base + BitVec.ofNat 64 j.val)) :
    HasImage base n := by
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




theorem widen {P Q : Word → Prop} (h : Stable P m n) (sub : ∀ a, P a → Q a) : Stable Q m n :=
  ⟨h.1,h.2.1,h.2.2.1,fun a ha => h.2.2.2 a (fun hp => ha (sub a hp))⟩

theorem thenWrite {P : Word → Prop} {o : Memory} (h : Stable P m n) (g : Stable P n o) : Stable P m o :=
  ⟨fun a => (g.1 a).trans (h.1 a),fun a k ha => g.2.1 _ _ (h.2.1 a k ha),
    fun a k => (g.2.2.1 a k).trans (h.2.2.1 a k),
    fun a ha => (g.2.2.2 a ha).trans (h.2.2.2 a ha)⟩

theorem frameWord {a : Word} (s : State) (i : Nat) (h : i+8 ≤ 32)
    (ha : Contains (frame s+word i) 8 a) : localBytes s a := subrange i h ha

theorem stateWord {a : Word} {i : Nat} (h : GSAlloc.Slot q.heap i)
    (ha : Contains (ptr s+word i) 8 a) : stateBytes s q a := subrange i h.2 ha

theorem loaded (e : CallBoundary b s q) (h : Stable (owned s q) s.mem n) : HasImage b n :=
  image_transport e.code fun j => h.2.2.2 _ fun a => (e.separate _ (.inl a)).1 ⟨j,rfl⟩

theorem alignment (e : CallBoundary b s q) : (frame s).toNat % 16 = 0 ∧
    (frame s+16).toNat % 8 = 0 ∧ (frame s+16).toNat + 8 ≤ 2^64 := by
  have := e.stackAlignment
  have := e.stackExtent
  unfold frame
  bv_omega

theorem byteStable {m n : Memory} {P : Word → Prop} (h : Stable P m n)
    {a : Word} (ha : P a) (x : Byte) : Stable P m (n.write8 a x) := by
  refine ⟨fun p => (write8_perm _ _ _ _).trans (h.1 p),
    fun _ _ r => PeerEvict.ARM64.writeByteReadable _ _ _ (h.2.1 _ _ r),
    fun p k => by rw [← h.2.2.1]; simp only [Memory.canWrite,write8_allPerm],?_⟩
  exact fun p out => (PeerEvict.ARM64.cellByteWrite n a p x (fun e => out (e.symm ▸ ha))).trans (h.2.2.2 _ out)



open SeenFind (AtByte)

abbrev peek := Memory.read64
abbrev poke := Memory.write64
theorem unchanged (m : Memory) (P : Word → Prop) : Stable P m m :=
  Stable.refl _ _

theorem kept {P : Word → Prop} {m n : Memory} (h : Stable P m n) {x : Word}
    (g : ∀ a, AtByte x 8 a → ¬P a) : peek n x = peek m x :=
  h.read64 (fun i hi => g _ ⟨⟨i,hi⟩,rfl⟩)

theorem changed {P : Word → Prop} {m n : Memory} (h : Stable P m n) (x v : Word)
    (g : ∀ a, AtByte x 8 a → P a) : Stable P m (poke n x v) :=
  h.word g

theorem freshWord {m : Memory} {x y : Word} (v : Word)
    (sep : ∀ a, AtByte x 8 a → ¬AtByte y 8 a) :
    peek (poke m y v) x = peek m x :=
  kept (changed (unchanged m (AtByte y 8)) y v (fun _ h => h)) sep

theorem stackRange {x : Word} {j : Nat} (ok : j+8 ≤ 32)
    (h : AtByte (frame s+word j) 8 x) : localBytes s x :=
  (subrange j ok h)
theorem requestRange {x : Word} {j : Nat} (ok : j+8 ≤ 80)
    (h : AtByte ((arg s)+word j) 8 x) : requestBytes s x :=
  (subrange j ok h)
theorem heapRange {x : Word} {j : Nat} (ok : GSAlloc.Slot q.heap j)
    (h : AtByte ((ptr s)+word j) 8 x) : stateBytes s q x :=
  (subrange j ok.2 h)

theorem baseRange {x : Word} (h : AtByte (arg s) 8 x) : requestBytes s x :=
  requestRange (j:=0) (by decide) (by simpa [word,GSRpc.word,GSAlloc.word] using h)
theorem stackBase {x : Word} (h : AtByte (frame s) 8 x) : localBytes s x :=
  stackRange (j:=0) (by decide) (by simpa [word,GSRpc.word,GSAlloc.word] using h)

theorem spilled (s : State) : Stable (localBytes s) s.mem (spills s) := by

  unfold spills
  apply changed
  · apply changed
    · apply changed
      · exact changed (unchanged _ _) _ _ (fun _ h => stackBase h)
      exact fun _ h => stackRange (j:=8) (by decide) h
    exact fun _ h => stackRange (j:=16) (by decide) h
  exact fun _ h => stackRange (j:=24) (by decide) h

def setupArea (s : State) (x : Word) := localBytes s x ∨ requestBytes s x


def buffered (s : State) (_q : Request) := spills s
def sized (s : State) (q : Request) := poke (buffered s q) ((arg s)+16) (rpc q).length

theorem bufferOk (s : State) (q : Request) : Stable (setupArea s) s.mem (buffered s q) :=
  widen (spilled s) (fun _ z => .inl z)

theorem firstStore (s : State) (q : Request) : Stable (setupArea s) s.mem (sized s q) :=
  changed (bufferOk s q) _ _ (fun _ z => .inr (requestRange (j:=16) (by decide) z))

theorem preparedOk (s : State) (q : Request) : Stable (setupArea s) s.mem (saved s q) :=
  changed (firstStore s q) _ _ (fun _ z => .inr (requestRange (j:=24) (by decide) z))

theorem submittedOk (b : Word) (s : State) (q : Request) : Stable (setupArea s) s.mem (submitted b s q) :=
  preparedOk s q

theorem inside (s : State) (q : Request) (x : Word) (h : setupArea s x) : owned s q x :=
  h.imp_right Or.inr

theorem argsRead (_e : CallBoundary b s q) (j : Nat) (_ok : j+8 ≤ 80) :
    peek (submitted b s q) ((arg s)+word j) = peek (saved s q) ((arg s)+word j) :=
  by rfl

theorem input (e : CallBoundary b s q) : GSRpc.Inputs (peek (submitted b s q)) (ptr s) (arg s) (rpc q) := by
  apply rpcInputs e.valid e.fields
  · refine (argsRead e 16 (by decide)).trans ?_
    unfold saved prepare
    refine Eq.trans (freshWord (m:=sized s q) (x:=(arg s)+16) (y:=(arg s)+24) 1 ?_) (readWordWrite (buffered s q) ((arg s)+16) (rpc q).length)
    exact fun _ h => GSRpc.separateWords (p:=(arg s)) (i:=16) (j:=24) (by decide) (by decide) (by decide) h
  · exact (argsRead e 24 (by decide)).trans (readWordWrite (sized s q) ((arg s)+24) 1)
  intro j sj
  refine kept (submittedOk b s q) ?_
  intro a ha
  have st := heapRange sj ha
  exact fun z => z.elim (e.disjoint a st) (e.unaliased a (.inr st))

theorem held (e : CallBoundary b s q) : peek (submitted b s q) ((arg s)+40) = word q.push.peer := by
  refine (argsRead e 40 (by decide)).trans ?_
  refine (freshWord (m:=sized s q) (x:=(arg s)+40) (y:=(arg s)+24) 1 ?_).trans ?_
  · exact fun _ h => apart (p:=(arg s)) (i:=40) (j:=24) (by decide) (by decide) (by decide) h
  refine (freshWord (m:=buffered s q) (x:=(arg s)+40) (y:=(arg s)+16) (rpc q).length ?_).trans ?_
  · exact fun _ h => apart (p:=(arg s)) (i:=40) (j:=16) (by decide) (by decide) (by decide) h
  exact (kept (spilled s) (fun x h hs =>
    e.unaliased x (.inl hs) (requestRange (j:=40) (by decide) h))).trans e.fields.peer

theorem topicHeld (e : CallBoundary b s q) : peek (submitted b s q) ((arg s)+48) = q.topic := by
  refine (argsRead e 48 (by decide)).trans ?_
  refine (freshWord (m:=sized s q) (x:=(arg s)+48) (y:=(arg s)+24) 1 ?_).trans ?_
  · exact fun _ h => apart (p:=(arg s)) (i:=48) (j:=24) (by decide) (by decide) (by decide) h
  refine (freshWord (m:=buffered s q) (x:=(arg s)+48) (y:=(arg s)+16) (rpc q).length ?_).trans ?_
  · exact fun _ h => apart (p:=(arg s)) (i:=48) (j:=16) (by decide) (by decide) (by decide) h
  exact (kept (spilled s) (fun x h hs =>
    e.unaliased x (.inl hs) (requestRange (j:=48) (by decide) h))).trans e.fields.topic

theorem innerHeld (e : CallBoundary b s q) : peek (submitted b s q) ((arg s)+56) = inner q := by
  refine (argsRead e 56 (by decide)).trans ?_
  refine (freshWord (m:=sized s q) (x:=(arg s)+56) (y:=(arg s)+24) 1 ?_).trans ?_
  · exact fun _ h => apart (p:=(arg s)) (i:=56) (j:=24) (by decide) (by decide) (by decide) h
  refine (freshWord (m:=buffered s q) (x:=(arg s)+56) (y:=(arg s)+16) (rpc q).length ?_).trans ?_
  · exact fun _ h => apart (p:=(arg s)) (i:=56) (j:=16) (by decide) (by decide) (by decide) h
  exact (kept (spilled s) (fun x h hs =>
    e.unaliased x (.inl hs) (requestRange (j:=56) (by decide) h))).trans e.fields.subscribe

theorem wantsHeld (e : CallBoundary b s q) : peek (submitted b s q) ((arg s)+64) = flag (wants q) := by
  refine (argsRead e 64 (by decide)).trans ?_
  refine (freshWord (m:=sized s q) (x:=(arg s)+64) (y:=(arg s)+24) 1 ?_).trans ?_
  · exact fun _ h => apart (p:=(arg s)) (i:=64) (j:=24) (by decide) (by decide) (by decide) h
  refine (freshWord (m:=buffered s q) (x:=(arg s)+64) (y:=(arg s)+16) (rpc q).length ?_).trans ?_
  · exact fun _ h => apart (p:=(arg s)) (i:=64) (j:=16) (by decide) (by decide) (by decide) h
  exact (kept (spilled s) (fun x h hs =>
    e.unaliased x (.inl hs) (requestRange (j:=64) (by decide) h))).trans e.fields.wantsBit

theorem sendsHeld (e : CallBoundary b s q) : peek (submitted b s q) ((arg s)+72) = flag (sends q) := by
  refine (argsRead e 72 (by decide)).trans ?_
  refine (freshWord (m:=sized s q) (x:=(arg s)+72) (y:=(arg s)+24) 1 ?_).trans ?_
  · exact fun _ h => apart (p:=(arg s)) (i:=72) (j:=24) (by decide) (by decide) (by decide) h
  refine (freshWord (m:=buffered s q) (x:=(arg s)+72) (y:=(arg s)+16) (rpc q).length ?_).trans ?_
  · exact fun _ h => apart (p:=(arg s)) (i:=72) (j:=16) (by decide) (by decide) (by decide) h
  exact (kept (spilled s) (fun x h hs =>
    e.unaliased x (.inl hs) (requestRange (j:=72) (by decide) h))).trans e.fields.sendsBit

theorem topicGrant (v : Valid q) : GSAlloc.Slot q.heap (q.topic.toNat + 16) := by
  have h := v.topic
  unfold GSAlloc.Slot GSAlloc.Request.extent
  omega

theorem topicAddr (p : Word) (q : Request) :
    p + word (q.topic.toNat+16) = topicSlot p q+16 := by
  simp [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,topicSlot,BitVec.add_assoc]

theorem initialCount (e : CallBoundary b s q) : peek (spills s) (topicSlot (ptr s) q+16) = count q := by
  refine (kept (spilled s) ?_).trans e.fields.count
  intro x hx
  rw [← topicAddr] at hx
  exact e.disjoint x (heapRange (topicGrant e.valid) hx)

theorem initialTopic (e : CallBoundary b s q) : peek (spills s) ((arg s)+48) = q.topic :=
  (kept (spilled s) (fun x h hs =>
    e.unaliased x (.inl hs) (requestRange (j:=48) (by decide) h))).trans e.fields.topic

end Libp2p.GSSendSub.ARM64
