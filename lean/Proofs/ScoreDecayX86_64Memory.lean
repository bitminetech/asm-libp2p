import Proofs.ScoreDecayWords
import Proofs.StreamQueueX86_64Memory
import Proofs.ScoreDecayX86_64Segments
import Models.ScoreDecayX86_64Contract
namespace Libp2p.ScoreDecay.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 130000
set_option linter.unusedSimpArgs false

variable {v w : Store} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

theorem loaded {n : Mem} (e : Boundary r b s q v) (h : Stable (owned s q) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩

theorem chain {P : Val → Prop} {o : Mem} (x : Stable P m n) (y : Stable P n o) : Stable P m o :=
  fun a h => (y a h).trans (x a h)

theorem sub {p a : Word} {n w : Nat} (i : Nat) (hi : i+n ≤ w)
    (h : Region (p+word i) n a) : Region p w a := by
  obtain ⟨j,hj,rfl⟩ := h
  exact ⟨i+j,by omega,by simp only [word,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem wrote {P : Val → Prop} (st : Stable P m n) {p v : Word}
    (fit : ∀ a, Region p 8 a → P a) : Stable P m (write n p v) := st.word fit
theorem stored (m : Mem) (p v : Word) : read (write m p v) p = v := readStored _ _ _


theorem pushed (s : Cpu) : Stable (localBytes s) s.mem (firstPush s) := by
  unfold firstPush
  refine wrote (self (localBytes s) s.mem) (p:=s.regs.rsp-8) (v:=s.regs.rbx) ?_
  intro a h
  apply sub (p:=frame s) 16 (by decide : 16+8 ≤ 24)
  rw [show frame s + word 16 = s.regs.rsp-8 by unfold frame word; bv_omega]
  exact h

theorem paired (s : Cpu) : Stable (localBytes s) s.mem (pair s) := by
  unfold pair
  refine wrote (pushed s) (p:=s.regs.rsp-16) (v:=s.regs.rbp) ?_
  intro a h
  apply sub (p:=frame s) 8 (by decide : 8+8 ≤ 24)
  rw [show frame s + word 8 = s.regs.rsp-16 by unfold frame word; bv_omega]
  exact h

def Rest (s : Cpu) (q : Request) (a : Word) := Region (link s) 8 a ∨ edited s q a

theorem allChanges (h : Stable (Rest s q) (pair s) m) : Stable (owned s q) s.mem m :=
  chain (weaken (paired s) (fun _ d => .inl (.inl d)))
    (weaken h (fun _ d => d.elim (fun g => .inl (.inr g)) Or.inr))

theorem scratchRead (e : Boundary r b s q v) {P : Word → Prop} (h : Stable P m n)
    (subP : ∀ a, P a → scratch s a) (k : Nat) (fit : Fits q k) :
    view s n k = view s m k := by

  exact h.read fun _ g hp => e.stackApart _ (subP _ hp) (sub k fit.2 g)

theorem atPair (e : Boundary r b s q v) : Snapshot q v (view s (pair s)) :=
  e.fields.change e.valid (scratchRead e (paired s) (fun _ h => .inl h))

theorem stateWrite (e : Boundary r b s q v) (st : Stable (Rest s q) (pair s) m)
    (snap : Snapshot q w (view s m)) {j : Job} (slot : Slot q j) :
    let next := write m (ptr s+word j.counter) (decay (w j.counter) (w j.factor) (w 976))
    Stable (Rest s q) (pair s) next ∧ Snapshot q (applyOne decay w j) (view s next) := by
  intro next
  have hc := e.valid.scores (.counter slot)
  constructor
  · exact st.word (fun _ h => .inr ⟨j,slot,h⟩)
  apply snap.update e.valid slot decay
  · exact readStored _ _ _
  intro k hk ne
  have writes : Stable (Region (ptr s+word j.counter) 8) m next :=
    (self _ _).word (fun _ h => h)

  apply writes.read
  rintro _ ⟨i,hi,rfl⟩ ⟨l,hl,eq⟩
  exact disjoint e.valid hk hc ne _ _ _ hi hl eq

theorem pushLink {back : Word} (st : Stable (Rest s q) (pair s) m) :
    Stable (Rest s q) (pair s) (write m (link s) back) :=
  st.word (fun _ h => .inl h)

theorem pushFields (e : Boundary r b s q v) (back : Word)
    (snap : Snapshot q w (view s m)) :
    Snapshot q w (view s (write m (link s) back)) :=
  snap.change e.valid (scratchRead e ((self (Region (link s) 8) m).word (fun _ h => h))
    (fun _ h => .inr h))

theorem stackKeep (e : Boundary r b s q v) (st : Stable (Rest s q) (pair s) m)
    (i : Nat) (hi : i+8 ≤ 24) :
    read m (frame s+word i) = read (pair s) (frame s+word i) := by

  apply st.read
  rintro a ha (linkHit|⟨j,h,hit⟩)
  · obtain ⟨k,hk,rfl⟩ := ha
    obtain ⟨l,hl,eq⟩ := linkHit
    unfold link word at eq; bv_omega
  · exact e.stackApart _ (.inl (sub i hi ha)) (sub j.counter (e.valid.scores (.counter h)).2 hit)

theorem preservedPair (e : Boundary r b s q v) (st : Stable (Rest s q) (pair s) m) :
    read m (frame s+8) = s.regs.rbp ∧ read m (frame s+16) = s.regs.rbx ∧
    read m s.regs.rsp = ret s := by
  have h : Stable (Region (s.regs.rsp-16) 8) (firstPush s) (pair s) :=
    by unfold pair; exact wrote (self (Region (s.regs.rsp-16) 8) (firstPush s)) (p:=s.regs.rsp-16) (v:=s.regs.rbp) (fun _ a => a)
  refine ⟨(stackKeep e st 8 (by decide)).trans ?_, (stackKeep e st 16 (by decide)).trans ?_, ?_⟩
  · rw [show frame s + word 8 = s.regs.rsp-16 by unfold frame word; bv_omega]
    exact stored _ _ _
  · rw [show frame s + word 16 = s.regs.rsp-8 by unfold frame word; bv_omega]
    refine Eq.trans (h.read ?_) (stored _ _ _)
    rintro _ ⟨i,hi,rfl⟩ ⟨k,hk,eq⟩; bv_omega
  · exact (allChanges st).read fun _ ha hz => (e.separate _ hz).2 ha

end Libp2p.ScoreDecay.X86_64
