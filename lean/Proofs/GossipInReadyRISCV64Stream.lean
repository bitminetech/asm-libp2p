import Proofs.GossipInReadyRISCV64Snapshot
import Proofs.StreamIndexRISCV64Equal

noncomputable section
namespace Libp2p.GossipInReady.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites address_offset region_contains_offset)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {c : Call} {p : Mapping} {s t u v : Machine}

open VarintLength.RISCV64 (aligned_offset)

private theorem extendStream (before : Stable p s t) (during : StreamIndex.RISCV64.Stable p t u) :
    Stable p s u := by
  refine before.trans ⟨?_,during.1.tags,during.1.effects,during.1.cycles,during.1.choices,during.2⟩
  intro r untouched
  apply during.1.registers
  cases r <;> simp_all [volatile, StreamIndex.RISCV64.volatile]

private theorem readableStream {a : Address} (h : StreamIndex.RISCV64.Readable c.streamCall a) : c.readable a := by
  rcases h with rfl | eq
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inr (.inl eq)))

private theorem safeStream (e : Entry c p s) {a : Address} (safe : PeerSafe c p a) :
    StreamIndex.RISCV64.PeerSafe c.streamCall p a := by
  refine ⟨safe.1,?_,?_,?_,?_,?_⟩
  · exact fun i hi => safe.2 c.streamText (by simp [Call.regions]) _
      (region_contains_offset _ e.streamValid i hi)
  · intro addr ha i hi
    obtain ⟨r,mem,span⟩ := e.readableSpan (readableStream ha)
    exact safe.2 r mem _ (span i hi)
  · intro i hi
    have eq := e.contiguous (c.slot 3) (.inl ⟨3,rfl⟩) i hi
    apply Ne.symm
    change address (p.physical (c.slot 3)) i ≠ a
    rw [← eq]
    exact safe.2 c.frame (by simp [Call.regions]) _ (slotSpan e 3 i hi)
  · intro i hi
    exact safe.2 c.text (by simp [Call.regions]) _ (code_span _ e.textValid 14 2 (by decide) i hi)
  · intro i hi
    exact safe.2 c.state (by simp [Call.regions]) _
      (region_contains_offset c.state e.geometry.stateSpan i hi)

private theorem liftStream (e : Entry c p s) {events : List StreamIndex.RISCV64.Observation}
    (run : StreamIndex.RISCV64.ClosedExecution (streamEntry c.base) (streamResume c.base)
      (StreamIndex.RISCV64.PeerSafe c.streamCall p) t events u) :
    ClosedRun c p (events.map (streamEvent c.base)) t u := by
  induction run with
  | done => exact .done _
  | next edge _ ih =>
    refine .next ?_ ih
    intro writes safe
    exact .stream (edge writes fun w hw => safeStream e (safe w hw))

private theorem returnedStream {base stop : Address} {events : List StreamIndex.RISCV64.Observation}
    (run : StreamIndex.RISCV64.FirstReturn base stop t events u) : u.regs.get? .PC = some stop := by
  induction run with
  | done _ returned => exact returned
  | next _ _ _ _ _ _ _ _ ih => exact ih

theorem certifyStream (e : Entry c p s) (st : StateAt c p s t 3) :
    StreamIndex.RISCV64.Boundary c.streamCall p t ∧ c.streamCall.result p t = savedValue c 3 := by
  have fit := headerSize e
  have table : c.streamCall.start p t = c.request.streamTable :=
    st.state e (by decide) 1312 (by omega)
  have count : c.streamCall.count p t = c.request.streamCount := by
    have atCount : c.streamCall.tableField + 8 = address c.request.state 1320 := by
      change c.request.state + 1312#64 + 8#64 = _
      rw [BitVec.add_assoc]; rfl
    rw [StreamIndex.RISCV64.Call.count, atCount]
    exact congrArg BitVec.toNat (st.state e (by decide) 1320 (by omega))
  have size := st.state e (by decide) 0 (by omega)
  simp only [address, BitVec.add_zero] at size
  have arg : c.streamCall.inputOffset p t = c.request.streamOffset :=
    st.query e (by decide)
  refine ⟨?_, by rw [StreamIndex.RISCV64.Call.result,table,arg]; rfl⟩
  have insideResume : Span c.text (streamResume c.base) 2 :=
    code_span c.base e.textValid 14 2 (by decide)
  have outside : ∀ site ∈ StreamIndex.RISCV64.sites,
      streamEntry c.base + BitVec.ofNat 64 site.offset ≠ streamResume c.base := by
    intro site member eq
    have limit := (StreamIndex.RISCV64.site_bounds member).1
    have h1 : c.text.Contains (streamResume c.base) := by simpa using insideResume 0 (by decide)
    have h2 : c.streamText.Contains (streamEntry c.base + BitVec.ofNat 64 site.offset) :=
      region_contains_offset _ e.streamValid _ (by change _ < StreamIndex.RISCV64.executableExtent; omega)
    exact e.textStream _ h1 _ h2 (congrArg p.physical eq.symm)
  have writable : c.writable (c.slot 3) := Or.inl ⟨3,rfl⟩
  have physicalOutput (j : Nat) (bound : j < 8) :
      p.physical (c.slot 3 + BitVec.ofNat 64 j) = p.physical (c.slot 3) + BitVec.ofNat 64 j :=
    e.contiguous _ writable _ bound
  have kept (v : Machine) (h : StreamIndex.RISCV64.Stable p t v) : Stable p s v := extendStream st.stable h
  refine {
    layout := by rw [table, count]; exact e.geometry.streams
    sizeWord := congrArg BitVec.toNat size
    offsetValid := by rw [table, count, arg]; exact e.geometry.stream
    codeValid := e.streamValid
    stateValid := e.geometry.stateSpan
    stateReadable := e.stateReadable
    inputValid := e.geometry.querySpan
    outputValid := slotValid e 3
    even := e.streamEven
    returnEven := aligned_offset c.base e.textEven 14 (by decide)
    returnOutside := outside
    stateAligned := e.geometry.stateAligned
    inputAligned := e.geometry.queryAligned
    outputAligned := slotAligned e 3
    profile := fun v h => ⟨(e.profile v (kept v h)).compressed,
      (e.profile v (kept v h)).noLandingPads, e.multiply v (kept v h)⟩
    fetch := fun v h a width sized span => e.fetch v (kept v h) a width sized (.inr (.inl span))
    read := fun v h a perm => e.read v (kept v h) a (readableStream perm)
    readUnmasked := fun v h a perm => e.unmasked v (kept v h) a (readableStream perm)
    dataProfile := fun v h => e.dataProfile v (kept v h)
    write := fun v h => e.write v (kept v h) _ writable
    contiguous := physicalOutput
    ordinaryOutput := e.ordinary _ writable
    separateCode := ?_
    separateReaders := ?_
    separateState := ?_
    separateReturn := ?_ }
  · intro i hi j hj
    change _ ≠ p.physical (c.slot 3) + BitVec.ofNat 64 j
    rw [← physicalOutput j hj]
    exact (e.frameStream _ (slotSpan e 3 j hj) _
      (region_contains_offset c.streamText e.streamValid _ hi)).symm
  · intro a read i hi j hj
    change _ ≠ p.physical (c.slot 3) + BitVec.ofNat 64 j
    rw [← physicalOutput j hj]
    rcases read with rfl | rfl
    · exact (e.frameInput _ (slotSpan e 3 j hj) _ (region_contains_offset c.arg e.geometry.querySpan i hi)).symm
    · exact (e.frameState _ (slotSpan e 3 j hj) _ (stateSpan e (k := 1312) (by omega) i hi)).symm
  · intro i hi j hj
    change _ ≠ p.physical (c.slot 3) + BitVec.ofNat 64 j
    rw [← physicalOutput j hj]
    exact (e.frameState _ (slotSpan e 3 j hj) _
      (region_contains_offset c.state e.geometry.stateSpan _ hi)).symm
  · intro i hi j hj
    change _ ≠ p.physical (c.slot 3) + BitVec.ofNat 64 j
    rw [← physicalOutput j hj]
    exact (e.frameText _ (slotSpan e 3 j hj) _ (insideResume i hi)).symm

theorem invokeStream (e : Entry c p s) (st : StateAt c p s t 3)
    (pc : t.regs.get? .PC = some (streamEntry c.base))
    (stack : t.regs.get? .x2 = some c.frameBase)
    (state : t.regs.get? .x10 = some c.request.state)
    (arg : t.regs.get? .x11 = some (c.request.query))
    (output : t.regs.get? .x12 = some (c.slot 3))
    (link : t.regs.get? .x1 = some (streamResume c.base)) :
    ∃ u, ClosedRun c p ((StreamIndex.RISCV64.trace c.streamCall).map (streamEvent c.base)) t u ∧
      StateAt c p s u 4 ∧ u.regs.get? .PC = some (streamResume c.base) ∧ u.regs.get? .x2 = some c.frameBase := by
  obtain ⟨boundary, result⟩ := certifyStream e st
  have atEntry : t.regs.get? .PC = some (StreamIndex.RISCV64.sitePC c.streamCall.base 0) := by
    change t.regs.get? .PC = some (streamEntry c.base + 0#64)
    rw [BitVec.add_zero]; exact pc
  have contract : StreamIndex.RISCV64.Entry c.streamCall p t :=
    ⟨boundary, st.loaded.stream, e.streamExec, atEntry, state, arg, output,
      ⟨c.frameBase,stack,stackAlign e⟩, link⟩
  obtain ⟨u, closed, stable, _, memory⟩ := StreamIndex.RISCV64.closed_refinement
    contract.boundary contract.loaded contract.pc contract.stateArg contract.indexArg
    contract.outputArg contract.link
  rw [result] at memory
  exact ⟨u,liftStream e closed,st.save e (by decide) (extendStream st.stable stable) memory,
    returnedStream closed.serial,(stable.1.registers .x2 rfl).trans stack⟩

end Libp2p.GossipInReady.RISCV64
