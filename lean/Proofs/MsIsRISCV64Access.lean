import Proofs.MsIsRISCV64Frame

namespace Libp2p.MsIs.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord address_offset region_contains_offset applyPeerWrites)
open ByteComparison.RISCV64 (jobAddress stackRegion linkSlot writeRegions readJob publicTrace)
set_option maxRecDepth 7000
set_option maxHeartbeats 3500000

variable {c : Call} {p : Placement} {s t u : Machine}

def Covers (outer inner : List Region) : Prop :=
  ∀ r ∈ inner, ∃ q ∈ outer, ∀ a, r.Contains a → q.Contains a

theorem writeCovers (e : Entry c p s) :
    Covers [c.frame,c.outputRegion] (writeRegions c.job c.out) := by
  intro r h
  simp only [writeRegions,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact ⟨c.frame,by simp,(nestedPart e).2⟩
  · exact ⟨c.outputRegion,by simp,fun _ h => h⟩

theorem readCovers (e : Entry c p s) :
    Covers (c.frame::c.inputs) (⟨c.job,48⟩ :: stackRegion c.job :: compareInputs c) := by
  intro r h
  simp only [compareInputs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ⟨c.frame,by simp,(jobPart e 48 (by decide)).2⟩
  · exact ⟨c.frame,by simp,(nestedPart e).2⟩
  · exact ⟨c.frame,by simp,(jobPart e 40 (by decide)).2⟩
  · exact ⟨c.recordRegion,by simp [Call.inputs],(leftPart e).2⟩
  · exact ⟨c.rightRegion,by simp [Call.inputs],fun _ h => h⟩

theorem childGranted (e : Entry c p s) {events : List Copy.RISCV64.Event}
    (bounds : ByteComparison.RISCV64.ObservationsWithin (callee c.base) c.job c.job c.out
      (compareInputs c) events) (ev : Copy.RISCV64.Event) (h : ev ∈ events) :
    Granted c (.inr ev) := by
  obtain ⟨code,data⟩ := bounds ev h
  refine ⟨code,?_⟩
  intro a ha
  obtain ⟨r,hr,span⟩ := data a ha
  have lift : Covers (if a.write then [c.frame,c.outputRegion] else c.frame::c.inputs)
      (if a.write then writeRegions c.job c.out else ⟨c.job,48⟩ :: stackRegion c.job :: compareInputs c) := by
    split
    · exact writeCovers e
    · exact readCovers e
  obtain ⟨q,hq,inc⟩ := lift r hr
  exact ⟨q,hq,fun i hi => inc _ (span i hi)⟩

theorem childSafe (e : Entry c p s) {writes : List Peer}
    (safe : ∀ w ∈ writes, PeerSafe c p w.1) : ByteComparison.RISCV64.SafeBatch p (callee c.base)
      (ByteComparison.RISCV64.protectedRegions c.job c.job c.out (compareInputs c)) writes := by
  intro w hw
  have x := (safe w hw).2
  refine ⟨(safe w hw).1,x c.compareText (by simp [Call.protected,Call.code]),
    x c.equalText (by simp [Call.protected,Call.code]),?_⟩
  intro r hr a ha
  have cover : r ∈ (⟨c.job,48⟩ :: stackRegion c.job :: compareInputs c) ∨
      r ∈ writeRegions c.job c.out := by
    simp only [ByteComparison.RISCV64.protectedRegions,writeRegions,List.mem_append,List.mem_cons,
      List.not_mem_nil] at hr ⊢
    rcases hr with (job|wr)|rd
    · exact Or.inl (Or.inl job)
    · exact Or.inr wr
    · exact Or.inl (Or.inr (Or.inr rd))
  rcases cover with rd|wr
  · obtain ⟨q,hq,inc⟩ := readCovers e r rd
    exact x q (by rcases List.mem_cons.mp hq with rfl|h <;> simp [Call.protected, *]) a (inc a ha)
  · obtain ⟨q,hq,inc⟩ := writeCovers e r wr
    exact x q (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; rcases hq with rfl|rfl <;> simp [Call.protected]) a (inc a ha)

theorem ownSpan (e : Entry c p s) (i : Fin 24) : Span c.text (sitePC c.base i) 4 :=
  code_span c.base (e.valid c.text (by simp [Call.protected,Call.code])) _ 4
    (site_bounds (show siteAt i ∈ sites from List.getElem_mem i.isLt)).1

theorem ownGranted (e : Entry c p s) (i : Fin 24) : Granted c (.inl i) := by
  refine ⟨ownSpan e i,?_⟩
  intro w a n data
  simp only [wrapperEvent] at data
  split at data <;> cases data
  · exact ⟨c.frame,by simp,slotSpan e 8⟩
  · exact ⟨c.lengthRegion,by simp [Call.inputs],lengthSpan e⟩
  · exact ⟨c.outputRegion,by simp,outputSpan e⟩
  · exact ⟨c.recordRegion,by simp [Call.inputs],headerSpan e 16 (by decide)⟩
  · exact ⟨c.recordRegion,by simp [Call.inputs],headerSpan e 8 (by decide)⟩
  · exact ⟨c.frame,by simp,slotSpan e 2⟩
  · exact ⟨c.frame,by simp,slotSpan e 3⟩
  · exact ⟨c.frame,by simp,slotSpan e 4⟩
  · exact ⟨c.frame,by simp,slotSpan e 5⟩
  · exact ⟨c.frame,by simp,slotSpan e 6⟩
  · exact ⟨c.frame,by simp,slotSpan e 7⟩
  · exact ⟨c.frame,by simp,slotSpan e 8⟩

end Libp2p.MsIs.RISCV64
