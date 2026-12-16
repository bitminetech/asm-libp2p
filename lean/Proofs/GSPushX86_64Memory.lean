import Proofs.GSPushX86_64Segments
import Proofs.GSPushFields
import Proofs.HeapFreeX86_64Equal

namespace Libp2p.GSPush.X86_64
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

def temporary (s : Cpu) (a : Word) := localBytes s a ∨ Region (s.regs.rsi+8) 8 a

theorem savedOk (b : Val) (s : Cpu) : Stable (temporary s) s.mem (saved b s) := by
  unfold saved declined write
  have st : Stable (temporary s) s.mem s.mem := fun _ _ => rfl
  exact (st.word (p := s.regs.rsi+8) (v := 0) (fun _ h => .inr h)).word
    (p := frame s) (v := b+152) (fun _ h => .inl (low h))

theorem within (a : Word) (h : temporary s a) : owned s q a := h.imp_right Or.inr

theorem loaded {n : Mem} (e : Boundary r b s q) (h : Stable (owned s q) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩

theorem heapInput (e : Boundary r b s q) :
    HeapFree.Inputs (read (saved b s)) s.regs.rdi s.regs.rsi q.heap := by
  constructor
  · exact ((savedOk b s).read (p := s.regs.rsi) (fun a ha h =>
      (e.separate _ (within a h)).2.2.1 ha)).trans e.fields.heap.1
  intro x hx
  refine ((savedOk b s).read (p := s.regs.rdi+word x.1) ?_).trans (e.fields.heap.2 x hx)
  intro a ha
  have st := wordInside (s:=s) (HeapFree.totalSlots e.valid.heap x hx) ha
  exact fun h => h.elim (e.disjoint _ st) (e.unaliased _ (.inr st))

end Libp2p.GSPush.X86_64
