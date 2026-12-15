import Proofs.ConnFreeX86_64Segments
import Proofs.ConnFreeFields
import Proofs.HeapFreeX86_64Equal

namespace Libp2p.ConnFree.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 250000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


def pending (s : Cpu) (q : Request) := Region (record s.regs.rdi q) 1680
def edited (s : Cpu) (q : Request) (a : Word) := localBytes s a ∨ pending s q a

theorem within (v : Valid q) (a : Word) (h : edited s q a) : owned s q a := by
  have := v.limit
  exact h.imp_right (fun x => asRegion.mp (subrange q.slot
    (by unfold HeapFree.Request.extent; omega) (asRegion.mpr x)))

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

theorem first (s : Cpu) (q : Request) :
    Stable (edited s q) s.mem (write s.mem (record s.regs.rdi q+128) 0) :=
  Stable.word (m := s.mem) (n := s.mem) (fun _ _ => rfl)
    (fun _ h => .inr (asRegion.mp (subrange 128 (by decide) (asRegion.mpr h))))

theorem dword (m : Mem) (p a : Val) (h : ¬Region p 4 a) :
    (zero32 m p).read a = m.read a :=
  VarintLength.X86_64.writeN_outside m p a 0 4 (fun i hi eq => h ⟨i,hi,eq⟩)

theorem second (s : Cpu) (q : Request) : Stable (edited s q) s.mem (cleared s q) := by
  intro a ha
  have hz : ¬Region (record s.regs.rdi q+4) 4 a :=
    fun z => ha (.inr (asRegion.mp (subrange 4 (by decide) (asRegion.mpr z))))
  unfold cleared clear
  exact (dword (write s.mem (record s.regs.rdi q+128) 0) _ a hz).trans (first s q a ha)

def charged (s : Cpu) (q : Request) (a : Word) := edited s q a ∨ Region (s.regs.rdi+1584) 8 a

theorem withinAll (v : Valid q) (a : Word) (h : charged s q a) : owned s q a :=
  h.elim (within v a) (fun x => .inr (wordInside (countSlot v) x))

theorem liveRead (e : Boundary r b s q) : (cleared s q).readSize .q (s.regs.rdi+1584) = word q.live := by
  refine ((second s q).read (p := s.regs.rdi+1584) ?_).trans e.fields.2.2.1
  rintro _ ⟨i,hi,rfl⟩ (l|⟨j,hj,eq⟩)
  · exact e.disjoint _ (wordInside (countSlot e.valid) ⟨i,hi,rfl⟩) l
  have := e.valid.lower
  have := e.valid.limit
  have z := e.valid.heap.extent
  unfold HeapFree.Request.extent at z
  unfold record word HeapFree.word at eq
  bv_omega

theorem countedOk (s : Cpu) (q : Request) : Stable (charged s q) s.mem (counted s q) := by
  have pre : Stable (charged s q) s.mem (cleared s q) :=
    fun a h => second s q a (fun z => h (.inl z))
  unfold counted debit write
  exact pre.word (p := s.regs.rdi+1584) (v := word (q.live-1)) (fun _ h => .inr h)

theorem third (s : Cpu) (q : Request) : Stable (charged s q) s.mem (marshalled s q) := by
  unfold marshalled write
  exact (countedOk s q).word (p := slot s) (v := q.heap.offset) (fun _ h => .inl (.inl (high h)))

theorem savedOk (b : Val) (s : Cpu) (q : Request) : Stable (charged s q) s.mem (saved b s q) := by
  unfold saved write
  exact (third s q).word (p := frame s) (v := b+65) (fun _ h => .inl (.inl (low h)))

theorem loaded {n : Mem} (e : Boundary r b s q) (h : Stable (charged s q) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ (withinAll e.valid _ hz)).1 ⟨i,List.mem_range.mp hi,rfl⟩

theorem loadedBefore {n : Mem} (e : Boundary r b s q) (h : Stable (edited s q) s.mem n) :
    ImageLoaded b n := loaded e (fun a out => h a (fun u => out (.inl u)))

theorem heapInput (e : Boundary r b s q) :
    HeapFree.Inputs (read (saved b s q)) s.regs.rdi (slot s) q.heap := by
  unfold HeapFree.Inputs HeapFree.Holds read
  constructor
  · have hw : Stable (Region (frame s) 8) (marshalled s q) (saved b s q) := by
      unfold saved write
      exact Stable.word (p := frame s) (v := b+65) (m := marshalled s q) (n := marshalled s q) (fun _ _ => rfl) (fun _ h => h)
    refine (hw.read (p := slot s) ?_).trans ?_
    case refine_2 => unfold marshalled write; exact readStored _ _ _
    rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,h⟩
    rw [slotEq] at h
    bv_omega
  intro x hx
  refine ((savedOk b s q).read (p := s.regs.rdi+word x.1) ?_).trans (e.fields.2.2.2 _ hx)
  rintro _ ⟨i,hi,rfl⟩ ((l|⟨j,hj,eq⟩)|⟨j,hj,eq⟩)
  · exact e.disjoint _ (wordInside (HeapFree.totalSlots e.valid.heap x hx) ⟨i,hi,rfl⟩) l
  · exact fieldApart e.valid hx s.regs.rdi hi hj eq
  exact HeapFree.apartWords e.valid.heap (HeapFree.totalSlots e.valid.heap x hx)
    (countSlot e.valid) (countApart e.valid hx) s.regs.rdi hi hj eq

end Libp2p.ConnFree.X86_64
