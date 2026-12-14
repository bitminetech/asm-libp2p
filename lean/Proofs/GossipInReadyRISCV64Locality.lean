import Proofs.GossipInReadyRISCV64Boundary
import Proofs.GossipInReadyRISCV64Commute
import Proofs.QEventRISCV64Support
import Proofs.QEventRISCV64Interleavings

noncomputable section
namespace Libp2p.GossipInReady.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites patchWord mappedBytes_peers patchWord_commute_peers
  region_contains_offset view_patch_peer patchByte)

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000


def ClosedStep (c : Call) (p : Mapping) (s t : Machine) (event : Observation) : Prop :=
  ∀ writes : List Peer, (∀ w ∈ writes, PeerSafe c p w.1) →
    Step c.base (applyPeerWrites s writes) (applyPeerWrites t writes) event

inductive ClosedRun (c : Call) (p : Mapping) : List Observation → Machine → Machine → Prop
  | done (s : Machine) : ClosedRun c p [] s s
  | next {s t u : Machine} {event : Observation} {events : List Observation} :
    ClosedStep c p s t event → ClosedRun c p events t u → ClosedRun c p (event :: events) s u

theorem observed_peers (base : Address) (i : Fin 27) (s : Machine) (writes : List Peer) :
    observed base (siteAt i) (applyPeerWrites s writes) = observed base (siteAt i) s := by
  have same : regValue (applyPeerWrites s writes) = regValue s := by
    funext idx
    unfold regValue
    split <;> first | rfl | rw [applyPeerWrites_regs]
  simp only [observed,same]

theorem Stable.peers {p : Placement} (s : Machine) (writes : List Peer)
    (safe : ∀ w ∈ writes, p.ordinary w.1) : Stable p s (applyPeerWrites s writes) :=
  let h := QEvent.RISCV64.stable_peers p s writes safe
  ⟨fun _ _ => by rw [applyPeerWrites_regs], h.1.tags, h.1.effects, h.1.cycles, h.1.choices, h.2⟩

private theorem view_peers (p : Placement) (s : Machine) (writes : List Peer) (address : Address)
    (apart : ∀ w ∈ writes, p.physical address ≠ w.1) :
    (p.view (applyPeerWrites s writes)).byteAt address = (p.view s).byteAt address := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (p.view (applyPeerWrites (patchByte s w.1 w.2) rest)).byteAt address = _
    rw [ih _ (fun v mem => apart v (by simp [mem])),
      view_patch_peer p s w.1 address w.2 (apart w List.mem_cons_self)]

theorem Loaded.peers {c : Call} {p : Placement} {s t : Machine} (entry : Entry c p s)
    (load : Loaded c p t) (writes : List Peer) (safe : ∀ w ∈ writes, PeerSafe c p w.1) :
    Loaded c p (applyPeerWrites t writes) := by
  constructor
  · intro i hi
    have placed := region_contains_offset _ entry.textValid i (by
      change i < executableExtent
      exact Nat.lt_of_lt_of_le hi (by decide +kernel : image.length ≤ executableExtent))
    change c.text.Contains (c.base + BitVec.ofNat 64 i) at placed
    rw [view_peers p t writes _ (fun w mem => (safe w mem).2 _ (by simp [Call.regions]) _ placed)]
    exact load.wrapper i hi
  · intro i hi
    have within : StreamIndex.RISCV64.image.length ≤ StreamIndex.RISCV64.executableExtent := by decide +kernel
    have placed := region_contains_offset _ entry.streamValid i (Nat.lt_of_lt_of_le hi within)
    change c.streamText.Contains (RISCV64.streamEntry c.base + BitVec.ofNat 64 i) at placed
    rw [view_peers p t writes _ (fun w mem => (safe w mem).2 _ (by simp [Call.regions]) _ placed)]
    exact load.stream i hi


  · intro i hi
    have within : PeerAt.RISCV64.image.length ≤ PeerAt.RISCV64.executableExtent := by decide +kernel
    have placed := region_contains_offset _ entry.peerValid i (Nat.lt_of_lt_of_le hi within)
    change c.peerText.Contains (RISCV64.peerEntry c.base + BitVec.ofNat 64 i) at placed
    rw [view_peers p t writes _ (fun w mem => (safe w mem).2 _ (by simp [Call.regions]) _ placed)]
    exact load.peer i hi


theorem prepare_peers (base : Address) (i : Fin 27) (s : Machine) (writes : List Peer) :
    prepare base i (applyPeerWrites s writes) = applyPeerWrites (prepare base i s) writes :=
  put_peers ..

theorem Entry.dataSpan {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    {a : Address} (h : c.readable a) : ∃ r ∈ [c.state,c.frame,c.arg], Span r a 8 := by
  have size : 2008 ≤ c.request.bytes := by
    have lower := e.geometry.streams.offsetAfterHeader
    have upper := e.geometry.streams.tableFits
    change 2008 ≤ c.request.streamTable.toNat at lower
    omega
  have state (k : Nat) (fit : k+8 ≤ c.request.bytes) : Span c.state (address c.request.state k) 8 := by
    intro i hi
    unfold address
    rw [VarintLength.RISCV64.address_offset]
    exact region_contains_offset c.state e.geometry.stateSpan _ (by change k + i < c.request.bytes; omega)
  rcases h with h | rfl | rfl | rfl | rfl
  · rcases e.writableSpan h with frame | buffer
    · exact ⟨c.frame,by simp,frame⟩
    · exact ⟨c.state,by simp,buffer⟩
  · exact ⟨c.arg,by simp,fun i hi => region_contains_offset c.arg e.geometry.querySpan i hi⟩
  · exact ⟨c.state,by simp,state _ (streamPeerWithin e.geometry)⟩
  · exact ⟨c.state,by simp,state _ (Nat.le_trans (by decide) size)⟩
  · exact ⟨c.state,by simp,state _ (Nat.le_trans (by decide) size)⟩

theorem Entry.readableSpan {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    {a : Address} (h : c.readable a) : ∃ r ∈ c.regions, Span r a 8 := by
  obtain ⟨r,mem,span⟩ := e.dataSpan h
  refine ⟨r,?_,span⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl <;> simp [Call.regions]

theorem Entry.closedWriteRegister {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (stable : Stable p s t) (loaded : Loaded c p t) (i : Fin 27)
    (pc : t.regs.get? .PC = some (sitePC c.base i))
    (r : Register) (v : RegisterType r) (apart : .nextPC ≠ r)
    (effect : (QEvent.RISCV64.executeScalar (siteAt i).scalar).run (prepare c.base i t) =
      .ok (.Retire_Success ()) (put (prepare c.base i t) r v)) (valid : arithmetic (siteAt i).scalar = true := by rfl) :
    ClosedStep c p t (put (put (prepare c.base i t) r v) .PC (sequential c.base i))
      (observed c.base (siteAt i) t) := by
  intro writes safe
  have st := stable.trans (Stable.peers t writes (fun w hw => (safe w hw).1))
  have code := loaded.peers e writes safe
  have current : (applyPeerWrites t writes).regs.get? .PC = some (sitePC c.base i) := by
    rw [applyPeerWrites_regs,pc]
  rw [← observed_peers c.base i t writes]

  have act := Commutes.arith valid effect writes
  rw [← prepare_peers,← put_peers,← prepare_peers] at act
  rw [← put_peers,← put_peers,← prepare_peers]
  exact e.writeRegister st code i current r v apart act

theorem Entry.closedStore {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (stable : Stable p s t) (loaded : Loaded c p t) (i : Fin 27)
    (pc : t.regs.get? .PC = some (sitePC c.base i))
    (src dst : regidx) (imm : BitVec 12) (word pointer address : Address)
    (instruction : (siteAt i).scalar = .STORE (imm, src, dst, 8))
    (known : (rX_bits src).run (prepare c.base i t) = .ok word (prepare c.base i t))
    (addressReg : (rX_bits dst).run (prepare c.base i t) = .ok pointer (prepare c.base i t))
    (effective : pointer + imm.signExtend 64 = address)
    (access : c.writable address) (aligned : address.toNat % 8 = 0) :
    let next := storeAdvanced p c.base i t address word
    ClosedStep c p t next (observed c.base (siteAt i) t) ∧ Stable p s next ∧ Loaded c p next := by
  obtain ⟨_,st',code'⟩ := e.store stable loaded i pc src dst imm word pointer address
    instruction known addressReg effective access aligned
  refine ⟨?_,st',code'⟩
  intro writes safe
  have st := stable.trans (Stable.peers t writes (fun w hw => (safe w hw).1))
  have code := loaded.peers e writes safe
  have current : (applyPeerWrites t writes).regs.get? .PC = some (sitePC c.base i) := by
    rw [applyPeerWrites_regs,pc]
  rw [← observed_peers c.base i t writes]

  have first := Commutes.readX src known writes
  have second := Commutes.readX dst addressReg writes
  rw [← prepare_peers] at first second
  have away : ∀ w ∈ writes, ∀ j < 8, w.1 ≠ p.physical address + BitVec.ofNat 64 j := by
    intro w hw j hj
    obtain ⟨r,member,span⟩ := e.readableSpan (.inl access)
    change w.1 ≠ GossipInReady.address (p.physical address) j
    rw [← e.contiguous _ access j hj]
    exact Ne.symm ((safe w hw).2 r member _ (span j hj))
  have edge := (e.store st code i current src dst imm word pointer address
    instruction first second effective access aligned).1
  simpa only [storeAdvanced,prepare_peers,patchWord_commute_peers _ _ _ _ away,put_peers] using edge

theorem Entry.closedLoad {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (stable : Stable p s t) (loaded : Loaded c p t) (i : Fin 27) (pc : t.regs.get? .PC = some (sitePC c.base i))
    (src dst : regidx) (reg : Register) (castWord : Address → RegisterType reg) (imm : BitVec 12) (pointer address : Address)
    (instruction : (siteAt i).scalar = .LOAD (imm, src, dst, false, 8))
    (known : (rX_bits src).run (prepare c.base i t) = .ok pointer (prepare c.base i t))
    (allowed : c.readable address) (effective : pointer + imm.signExtend 64 = address)
    (aligned : address.toNat % 8 = 0)
    (write : ∀ value, (wX_bits dst value).run (prepare c.base i t) = .ok () (put (prepare c.base i t) reg (castWord value)))
    (notNext : .nextPC ≠ reg) (volatileReg : volatile reg = true) :
    let word := mappedBytes (p.view t) address 8
    let next := advanceRegister c.base i t reg (castWord word)
    ClosedStep c p t next (observed c.base (siteAt i) t) ∧ Stable p s next ∧ Loaded c p next := by
  obtain ⟨_,st',code'⟩ := e.load stable loaded i pc src dst reg castWord imm pointer address
    instruction known allowed effective aligned write notNext volatileReg
  refine ⟨?_,st',code'⟩
  intro writes safe
  have st := stable.trans (Stable.peers t writes (fun w hw => (safe w hw).1))
  have code := loaded.peers e writes safe
  have current : (applyPeerWrites t writes).regs.get? .PC = some (sitePC c.base i) := by
    rw [applyPeerWrites_regs,pc]
  rw [← observed_peers c.base i t writes]

  have first := Commutes.readX src known writes
  rw [← prepare_peers] at first
  have assign (v : Address) := Commutes.writeX dst v (write v) writes
  simp only [← put_peers,← prepare_peers] at assign
  obtain ⟨r,member,span⟩ := e.readableSpan allowed
  have same := mappedBytes_peers p t address 8 writes
    (fun w hw j hj => (safe w hw).2 r member _ (span j hj))
  have edge := (e.load st code i current src dst reg castWord imm pointer address
    instruction first allowed effective aligned assign notNext volatileReg).1
  simpa only [same,advanceRegister,prepare_peers,put_peers] using edge

end Libp2p.GossipInReady.RISCV64
