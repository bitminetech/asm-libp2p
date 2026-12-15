import Proofs.StreamResetX86_64Segments
import Proofs.StreamResetView
import Proofs.HeapFreeX86_64Equal

namespace Libp2p.StreamReset.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 250000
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

theorem top {a : Val} (h : Region (slot s+8) 8 a) : localBytes s a := by
  rw [slotEq,BitVec.add_assoc] at h
  exact asRegion.mp (subrange 16 (by decide) (asRegion.mpr h))

def dirty (s : Cpu) (q : Request) (a : Val) := stateBytes s q a ∨ Region (frame s) 8 a ∨ Region (slot s) 8 a

theorem within {a} (h : dirty s q a) : owned s q a :=
  h.elim Or.inr (fun v => .inl (v.elim low high))

theorem initialStable (s : Cpu) : Stable (localBytes s) s.mem (initialFrame s) := by
  unfold initialFrame write
  exact Stable.word (p:=slot s+8) (v:=s.regs.rdi) (m:=s.mem) (n:=s.mem) (fun _ _ => rfl) (fun _ h => top h)

theorem topSlot {a : Val} (h : Region (slot s+16) 8 a) : localBytes s a := by
  rw [slotEq,BitVec.add_assoc] at h
  exact asRegion.mp (subrange 24 (by decide) (asRegion.mpr h))

theorem spilled (s : Cpu) (q : Request) : Stable (localBytes s) s.mem (spills s q) := by
  unfold spills write
  exact (initialStable s).word (p:=slot s+16) (v:=record s.regs.rdi q) (fun _ h => topSlot h)

theorem stateField (s : Cpu) (v : Valid q) (i : Nat) (a : i % 8 = 0) (l : i ≤ 104) {x : Word}
    (h : Region (record s.regs.rdi q+word i) 8 x) : stateBytes s q x := by
  rw [←fieldAddr] at h
  exact wordInside (fieldSlot v i a l) h

theorem fieldRights (e : Boundary r b s q) (i : Nat) (a : i % 8 = 0) (l : i ≤ 104) :
    r.read (record s.regs.rdi q+word i) 8 ∧ r.write (record s.regs.rdi q+word i) 8 := by
  rw [←fieldAddr]
  exact e.grants _ (fieldSlot e.valid i a l)

theorem stable {m : Mem} (st : Stable (dirty s q) (spills s q) m) : Stable (owned s q) s.mem m :=
  fun x hx => (st x (fun l => hx (within l))).trans (spilled s q x (fun v => hx (.inl v)))

theorem laws (e : Boundary r b s q) : Laws q s.regs.rdi read write :=
  ⟨HeapFree.X86_64.law e.valid.heap _,fun _ _ _ _ => readStored _ _ _⟩

theorem scratch (e : Boundary r b s q) (m : Mem) (x : Word) :
    ∀ i, HeapFree.Slot q.heap i →
      read (marshal b s m x) (s.regs.rdi+word i) = read m (s.regs.rdi+word i) := by
  intro i si
  have st : Stable (localBytes s) m (marshal b s m x) := by
    unfold marshal write
    apply Stable.word (p:=frame s) (v:=b+50)
    · exact Stable.word (p:=slot s) (v:=x) (m:=m) (n:=m) (fun _ _ => rfl) (fun _ h => high h)
    exact fun _ h => low h
  exact st.read (p:=s.regs.rdi+word i) (fun _ hj => e.disjoint _ (wordInside si hj))

theorem initial (e : Boundary r b s q) : AtHead q s.regs.rdi q.nodes (read (spills s q)) :=
  AtHead.transfer (load:=read s.mem) e.valid ⟨e.valid.members,e.fields.2.2.1,e.fields.2.1,e.fields.2.2.2⟩ (fun i hi =>
    (spilled s q).read (p:=s.regs.rdi+word i) (fun _ hj => e.disjoint _ (wordInside hi hj)))

theorem loaded {n : Mem} (e : Boundary r b s q) (h : Stable (owned s q) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩

end Libp2p.StreamReset.X86_64
