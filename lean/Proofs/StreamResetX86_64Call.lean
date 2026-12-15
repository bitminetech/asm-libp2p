import Proofs.StreamResetX86_64Setup

namespace Libp2p.StreamReset.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {h : Node} {xs : List Node}

theorem edited (e : Boundary r b s q) (d : ReadyAt b s t q (h::xs)) :
    Stable (dirty s q) (spills s q) (saved b s t q h xs) := by
  unfold saved marshal write
  exact ((d.memory.word (p:=record s.regs.rdi q+88) (v:=head xs) (fun _ hx =>
    .inl (stateField s e.valid 88 rfl (by decide) hx))).word (p:=slot s) (v:=h.offset)
    (fun _ hx => .inr (.inr hx))).word (p:=frame s) (v:=b+50) (fun _ hx => .inr (.inl hx))

theorem readSlot (s : Cpu) (b : Val) (m : Mem) (x : Word) :
    read (marshal b s m x) (slot s) = x := by
  have hw : Stable (Region (frame s) 8) (write m (slot s) x) (marshal b s m x) := by
    unfold marshal write
    exact Stable.word (p := frame s) (v := b+50) (m := m.writeSize .q (slot s) x)
      (n := m.writeSize .q (slot s) x) (fun _ _ => rfl) (fun _ h => h)
  refine (hw.read (p := slot s) ?_).trans (readStored _ _ _)
  rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩
  rw [slotEq] at eq
  bv_omega

theorem target (a : Args b s t u q h xs) : ret u = b+50 := by
  unfold ret
  rw [a.stack,a.memory,saved,marshal,write]
  exact readStored _ _ _

theorem boundary (e : Boundary r b s q) (d : ReadyAt b s t q (h::xs)) (a : Args b s t u q h xs) :
    HeapFree.X86_64.Boundary r (b-36400) u h := by
  have z := d.atHead.1 h List.mem_cons_self
  have lo := e.lower
  have hi := e.upper
  change b.toNat + 96 ≤ 2^64 at hi
  have sp := e.space
  have al := e.alignedStack
  have next : HeapFree.X86_64.ret u = b+50 := target a
  refine ⟨z.valid,?_,a.pc,a.live,e.leafCode,e.c77,e.c127,e.c130,e.c141,e.c161,e.c195,e.c198,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold HeapFree.X86_64.ImageLoaded
    rw [a.memory,←e.callee]
    apply List.map_congr_left
    intro i hi
    apply congrArg UInt8.ofBitVec
    exact stable (edited e d) _ (fun h => (e.separate _ h).2.1 ⟨i,List.mem_range.mp hi,rfl⟩)
  · change (b-36400).toNat + 204 ≤ 2^64
    bv_omega
  · rw [a.state,a.request,a.memory]
    exact ⟨readSlot _ _ _ _,(laws e).fields e.valid d.atHead (scratch e _ _)⟩
  · rw [a.request]; exact (e.stack _ (.inr (.inl rfl))).1
  · rw [a.state]; exact fun i si => e.grants i (z.slot si)
  · rw [a.request]; unfold slot; bv_omega
  · rw [a.request]; unfold slot; bv_omega
  · rw [a.state,z.extent]; exact e.stateSpan
  · rw [a.state]; exact e.stateAlignment
  · rw [a.stack]; unfold frame; bv_omega
  · rw [a.stack]; unfold frame; bv_omega
  · rintro x ⟨i,si,h⟩
    rw [a.state] at h
    have state := wordInside (z.slot si) h
    have sep := e.separate _ (.inr state)
    rw [a.request,a.stack,next]
    refine ⟨sep.2.1,fun v => e.disjoint _ state (high v),fun v => e.disjoint _ state (low v),?_⟩
    exact fun v => sep.1 (asRegion.mp (subrange 50 (by decide +kernel) (asRegion.mpr v)))
  · rw [a.stack]; exact (e.stack _ (.inl rfl)).1
  · rw [next]; exact e.canonicalNext
  · intro off hoff
    rw [next]
    have le : ∀ i ∈ HeapFree.X86_64.offsets, i < 204 := by decide +kernel
    have lim := le off hoff
    bv_omega

theorem keptTrans (a : Kept s t) (z : HeapFree.X86_64.Kept t u) : Kept s u := by
  unfold Kept at a ⊢
  unfold HeapFree.X86_64.Kept at z
  simp_all

end Libp2p.StreamReset.X86_64
