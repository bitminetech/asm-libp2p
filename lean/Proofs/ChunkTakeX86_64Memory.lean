import Proofs.ChunkTakeX86_64Segments
import Proofs.ChunkTakeFields
import Proofs.HeapFreeX86_64Equal

namespace Libp2p.ChunkTake.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem wordInside {i : Nat} (si : HeapFree.Slot q.heap i) {a : Val}
    (h : Region (s.regs.rdi + word i) 8 a) : stateBytes s q a :=
  asRegion.mp (subrange i si.2 (asRegion.mpr h))

theorem slotEq (s : Cpu) : slot s = frame s + 8 := by unfold frame slot; bv_omega

theorem low {a : Val} (h : Region (frame s) 8 a) : localBytes s a := by
  obtain ⟨i,hi,eq⟩ := h
  exact ⟨i,by omega,eq⟩

theorem high {a : Val} (h : Region (slot s) 8 a) : localBytes s a := by
  rw [slotEq] at h
  exact asRegion.mp (subrange 8 (by decide) (asRegion.mpr h))

theorem cellBytes {a x : Word} (h : Cell s.regs.rdi q x) (ha : Region x 8 a) :
    stateBytes s q a := by
  obtain ⟨i,si,rfl⟩ := h
  exact wordInside si ha

theorem grantCell (e : Boundary r b s q) {x : Word} (h : Cell s.regs.rdi q x) :
    r.read x 8 ∧ r.write x 8 := by
  obtain ⟨i,si,rfl⟩ := h
  exact e.grants _ si

theorem loaded {n : Mem} (e : Boundary r b s q) (h : Stable (owned s q) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩

variable {m n : Mem} {P Q : Val → Prop}

theorem byteStable (h : Stable P m n) {a : Val} (ha : P a) (x : Byte) :
    Stable P m (n.write a x) := fun p out =>
  (Mem.read_write_ne n a p x (fun e => out (e.symm ▸ ha))).trans (h _ out)



theorem widen (h : Stable P m n) (sub : ∀ a, P a → Q a) : Stable Q m n :=
  fun a out => h a (fun hp => out (sub _ hp))

def working (s : Cpu) (q : Request) (a : Word) := localBytes s a ∨ transport s q a
def revised (s : Cpu) (q : Request) (a : Word) :=
  working s q a ∨ Region (s.regs.rsi+8) 8 a ∨ Edited s.regs.rdi q a

theorem workOwned (a : Word) (h : working s q a) : owned s q a :=
  h.elim Or.inl (fun ht => .inr (.inr (.inr ht)))

theorem within (e : Boundary r b s q) (a : Word) (h : revised s q a) : owned s q a := by
  rcases h with w|r|ch
  · exact workOwned a w
  · exact .inr (.inr (.inl r))
  obtain ⟨i,si,hp,_⟩ := editedSlot e.valid ch
  exact .inr (.inl (wordInside si (asRegion.mp hp)))

theorem workOutside (e : Boundary r b s q) (a : Word) (h : stateBytes s q a) : ¬working s q a :=
  fun w => w.elim (e.disjoint _ h) (fun t => (e.apart _ t).1 h)

theorem copyStable {P : Word → Prop} {m n : Mem}
    (h : Stable P m n) (read : Word → Byte) (src dst : Word) (len : Nat)
    (fit : ∀ j < len, P (dst + word j)) :
    Stable P m (copy read Mem.write src dst n len) := by
  induction len generalizing src dst n with
  | zero => exact h
  | succ k ih =>
    apply ih (byteStable h (by simpa [word,HeapFree.word] using fit 0 (by omega)) (read src))
    intro j hj
    simpa [word,HeapFree.word,BitVec.ofNat_add,BitVec.add_assoc] using fit (1+j) (by omega)

theorem copiedOk (s : Cpu) (q : Request) : Stable (working s q) s.mem (copied s q) := by
  apply copyStable
  · exact fun _ _ => rfl
  · exact fun i hi => .inr ⟨i,hi,rfl⟩

theorem updatedOk (s : Cpu) (q : Request) : Stable (revised s q) s.mem (updated s q) := by
  unfold updated advance write
  apply Stable.word
  · apply Stable.word
    · apply Stable.word
      · exact widen (copiedOk s q) (fun _ h => .inl h)
      · exact fun _ h => .inr (.inl h)
    · exact fun _ h => .inr (.inr (.inl (asRegion.mpr h)))
  · exact fun _ h => .inr (.inr (.inr (.inl (asRegion.mpr h))))

theorem detachedOk (s : Cpu) (q : Request) : Stable (revised s q) s.mem (removed s q) := by
  unfold removed detach write
  split
  · apply Stable.word
    · apply Stable.word (updatedOk s q)
      exact fun _ h => .inr (.inr (.inr (.inr (.inl (asRegion.mpr h)))))
    · exact fun _ h => .inr (.inr (.inr (.inr (.inr (asRegion.mpr h)))))
  · apply Stable.word (updatedOk s q)
    exact fun _ h => .inr (.inr (.inr (.inr (.inl (asRegion.mpr h)))))

theorem outside (e : Boundary r b s q) (a : Word) (h : stateBytes s q a) (z : ¬Edited s.regs.rdi q a) :
    ¬revised s q a := fun t => t.elim (workOutside e _ h) (fun y => y.elim (e.unaliased a (.inr h)) z)

theorem savedOk (b : Val) (s : Cpu) (q : Request) : Stable (revised s q) s.mem (saved b s q) :=
  (detachedOk s q).word (p:=frame s) (v:=b+137) (fun _ h => .inl (.inl (low h)))

theorem nextWord (e : Boundary r b s q) :
    (updated s q).readSize .q (chunk s.regs.rdi q) = q.next := by
  refine ((updatedOk s q).read ?_).trans e.fields.next
  intro a ha
  have h := chunkCell e.valid s.regs.rdi 0 (by decide) (by decide)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at h
  exact outside e _ (cellBytes h ha) (nextProtected e.valid (asRegion.mpr ha))
theorem heapInput (e : Boundary r b s q) :
    HeapFree.Inputs (read (saved b s q)) s.regs.rdi s.regs.rsi q.heap := by
  constructor
  · exact ((savedOk b s q).read (p := s.regs.rsi) (fun a ha h =>
      (e.separate _ (within e a h)).2.2.1 ha)).trans e.fields.heap.1
  intro x hx
  refine ((savedOk b s q).read (p := s.regs.rdi+word x.1) ?_).trans (e.fields.heap.2 x hx)
  intro a ha
  have st := wordInside (s:=s) (HeapFree.totalSlots e.valid.heap x hx) ha
  obtain ⟨ne,lo⟩ := e.valid.metadata x hx
  exact outside e _ st (protectedSlot e.valid (HeapFree.totalSlots e.valid.heap x hx) lo ne
    (asRegion.mpr ha))

end Libp2p.ChunkTake.X86_64
