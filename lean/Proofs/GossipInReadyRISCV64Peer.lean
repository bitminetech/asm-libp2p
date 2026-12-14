import Proofs.GossipInReadyRISCV64Snapshot
import Proofs.PeerAtRISCV64Equal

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

private theorem extendPeer (before : Stable p s t) (during : PeerAt.RISCV64.Stable p t u) :
    Stable p s u := by
  refine before.trans ⟨?_,during.1.tags,during.1.effects,during.1.cycles,during.1.choices,during.2⟩
  intro r untouched
  apply during.1.registers
  cases r <;> simp_all [volatile, PeerAt.RISCV64.volatile]

private theorem readablePeer {a : Address} (h : PeerAt.RISCV64.Readable c.peerCall a) : c.readable a := by
  rcases h with rfl | eq
  · exact .inl (.inl ⟨4,rfl⟩)
  · exact .inr (.inr (.inr (.inr eq)))

private theorem safePeer (e : Entry c p s) {a : Address} (safe : PeerSafe c p a) :
    PeerAt.RISCV64.PeerSafe c.peerCall p a := by
  refine ⟨safe.1,?_,?_,?_,?_,?_⟩
  · exact fun i hi => safe.2 c.peerText (by simp [Call.regions]) _
      (region_contains_offset _ e.peerValid i hi)
  · intro addr ha i hi
    obtain ⟨r,mem,span⟩ := e.readableSpan (readablePeer ha)
    exact safe.2 r mem _ (span i hi)
  · intro i hi
    have eq := e.contiguous (c.slot 5) (.inl ⟨5,rfl⟩) i hi
    apply Ne.symm
    change address (p.physical (c.slot 5)) i ≠ a
    rw [← eq]
    exact safe.2 c.frame (by simp [Call.regions]) _ (slotSpan e 5 i hi)
  · intro i hi
    exact safe.2 c.text (by simp [Call.regions]) _ (code_span _ e.textValid 38 2 (by decide) i hi)
  · intro i hi
    exact safe.2 c.state (by simp [Call.regions]) _
      (region_contains_offset c.state e.geometry.stateSpan i hi)

private theorem liftPeer (e : Entry c p s) {events : List PeerAt.RISCV64.Observation}
    (run : PeerAt.RISCV64.ClosedExecution (peerEntry c.base) (peerResume c.base)
      (PeerAt.RISCV64.PeerSafe c.peerCall p) t events u) :
    ClosedRun c p (events.map (peerEvent c.base)) t u := by
  induction run with
  | done => exact .done _
  | next edge _ ih =>
    refine .next ?_ ih
    intro writes safe
    exact .peer (edge writes fun w hw => safePeer e (safe w hw))

private theorem returnedPeer {base stop : Address} {events : List PeerAt.RISCV64.Observation}
    (run : PeerAt.RISCV64.FirstReturn base stop t events u) : u.regs.get? .PC = some stop := by
  induction run with
  | done _ returned => exact returned
  | next _ _ _ _ _ _ _ _ ih => exact ih

theorem certifyPeer (e : Entry c p s) (st : StateAt c p s t 5) :
    PeerAt.RISCV64.Boundary c.peerCall p t ∧ c.peerCall.result p t = savedValue c 5 := by
  have fit := headerSize e
  have table : c.peerCall.start p t = c.request.peerTable :=
    st.state e (by decide) 1328 (by omega)
  have count : c.peerCall.count p t = c.request.peerCount := by
    have atCount : c.peerCall.tableField + 8 = address c.request.state 1336 := by
      change c.request.state + 1328#64 + 8#64 = _
      rw [BitVec.add_assoc]; rfl
    rw [PeerAt.RISCV64.Call.count, atCount]
    exact congrArg BitVec.toNat (st.state e (by decide) 1336 (by omega))
  have size := st.state e (by decide) 0 (by omega)
  simp only [address, BitVec.add_zero] at size
  have arg : c.peerCall.index p t = c.request.peerIndex :=
    st.word e (by decide) 4 (by decide)
  refine ⟨?_, by rw [PeerAt.RISCV64.Call.result,table,arg]; rfl⟩
  have insideResume : Span c.text (peerResume c.base) 2 :=
    code_span c.base e.textValid 38 2 (by decide)
  have outside : ∀ site ∈ PeerAt.RISCV64.sites,
      peerEntry c.base + BitVec.ofNat 64 site.offset ≠ peerResume c.base := by
    intro site member eq
    have limit := (PeerAt.RISCV64.site_bounds member).1
    have h1 : c.text.Contains (peerResume c.base) := by simpa using insideResume 0 (by decide)
    have h2 : c.peerText.Contains (peerEntry c.base + BitVec.ofNat 64 site.offset) :=
      region_contains_offset _ e.peerValid _ (by change _ < PeerAt.RISCV64.executableExtent; omega)
    exact e.textPeer _ h1 _ h2 (congrArg p.physical eq.symm)
  have writable : c.writable (c.slot 5) := Or.inl ⟨5,rfl⟩
  have physicalOutput (j : Nat) (bound : j < 8) :
      p.physical (c.slot 5 + BitVec.ofNat 64 j) = p.physical (c.slot 5) + BitVec.ofNat 64 j :=
    e.contiguous _ writable _ bound
  have kept (v : Machine) (h : PeerAt.RISCV64.Stable p t v) : Stable p s v := extendPeer st.stable h
  refine {
    layout := by rw [table, count]; exact e.geometry.peers
    sizeWord := congrArg BitVec.toNat size
    indexValid := by rw [arg, count]; exact e.geometry.peer
    codeValid := e.peerValid
    stateValid := e.geometry.stateSpan
    stateReadable := e.stateReadable
    inputValid := slotValid e 4
    outputValid := slotValid e 5
    even := e.peerEven
    returnEven := aligned_offset c.base e.textEven 38 (by decide)
    returnOutside := outside
    stateAligned := e.geometry.stateAligned
    inputAligned := slotAligned e 4
    outputAligned := slotAligned e 5
    profile := fun v h => ⟨(e.profile v (kept v h)).compressed,
      (e.profile v (kept v h)).noLandingPads, e.multiply v (kept v h)⟩
    fetch := fun v h a width sized span => e.fetch v (kept v h) a width sized (.inr (.inr span))
    read := fun v h a perm => e.read v (kept v h) a (readablePeer perm)
    readUnmasked := fun v h a perm => e.unmasked v (kept v h) a (readablePeer perm)
    dataProfile := fun v h => e.dataProfile v (kept v h)
    write := fun v h => e.write v (kept v h) _ writable
    contiguous := physicalOutput
    ordinaryOutput := e.ordinary _ writable
    separateCode := ?_
    separateReaders := ?_
    separateState := ?_
    separateReturn := ?_ }
  · intro i hi j hj
    change _ ≠ p.physical (c.slot 5) + BitVec.ofNat 64 j
    rw [← physicalOutput j hj]
    exact (e.framePeer _ (slotSpan e 5 j hj) _
      (region_contains_offset c.peerText e.peerValid _ hi)).symm
  · intro a read i hi j hj
    change _ ≠ p.physical (c.slot 5) + BitVec.ofNat 64 j
    rw [← physicalOutput j hj]
    rcases read with rfl | rfl
    · exact slotDistinct e 4 5 (by decide) i hi j hj
    · exact (e.frameState _ (slotSpan e 5 j hj) _ (stateSpan e (k := 1328) (by omega) i hi)).symm
  · intro i hi j hj
    change _ ≠ p.physical (c.slot 5) + BitVec.ofNat 64 j
    rw [← physicalOutput j hj]
    exact (e.frameState _ (slotSpan e 5 j hj) _
      (region_contains_offset c.state e.geometry.stateSpan _ hi)).symm
  · intro i hi j hj
    change _ ≠ p.physical (c.slot 5) + BitVec.ofNat 64 j
    rw [← physicalOutput j hj]
    exact (e.frameText _ (slotSpan e 5 j hj) _ (insideResume i hi)).symm

theorem invokePeer (e : Entry c p s) (st : StateAt c p s t 5)
    (pc : t.regs.get? .PC = some (peerEntry c.base))
    (stack : t.regs.get? .x2 = some c.frameBase)
    (state : t.regs.get? .x10 = some c.request.state)
    (arg : t.regs.get? .x11 = some (c.slot 4))
    (output : t.regs.get? .x12 = some (c.slot 5))
    (link : t.regs.get? .x1 = some (peerResume c.base)) :
    ∃ u, ClosedRun c p ((PeerAt.RISCV64.trace c.peerCall).map (peerEvent c.base)) t u ∧
      StateAt c p s u 6 ∧ u.regs.get? .PC = some (peerResume c.base) ∧ u.regs.get? .x2 = some c.frameBase := by
  obtain ⟨boundary, result⟩ := certifyPeer e st
  have atEntry : t.regs.get? .PC = some (PeerAt.RISCV64.sitePC c.peerCall.base 0) := by
    change t.regs.get? .PC = some (peerEntry c.base + 0#64)
    rw [BitVec.add_zero]; exact pc
  have contract : PeerAt.RISCV64.Entry c.peerCall p t :=
    ⟨boundary, st.loaded.peer, e.peerExec, atEntry, state, arg, output,
      ⟨c.frameBase,stack,stackAlign e⟩, link⟩
  obtain ⟨u, closed, stable, _, memory⟩ := PeerAt.RISCV64.closed_refinement
    contract.boundary contract.loaded contract.pc contract.stateArg contract.indexArg
    contract.outputArg contract.link
  rw [result] at memory
  exact ⟨u,liftPeer e closed,st.save e (by decide) (extendPeer st.stable stable) memory,
    returnedPeer closed.serial,(stable.1.registers .x2 rfl).trans stack⟩

end Libp2p.GossipInReady.RISCV64
