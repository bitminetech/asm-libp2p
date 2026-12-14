import Proofs.GossipInReadyRISCV64Stream
import Proofs.GossipInReadyRISCV64Peer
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

variable {c : Call} {p : Mapping} {s t u v : Machine}


theorem wrapperInside (e : Entry c p s) (i : Fin 27) : c.text.Contains (sitePC c.base i) := by
  have b := (site_bounds (show siteAt i ∈ sites from List.getElem_mem i.isLt)).1
  exact region_contains_offset c.text e.textValid (siteAt i).offset
    (by change (siteAt i).offset < executableExtent; omega)

theorem streamInside (e : Entry c p s) {i : StreamIndex.RISCV64.Site}
    (mem : i ∈ StreamIndex.RISCV64.sites) :
    c.streamText.Contains (streamEntry c.base + BitVec.ofNat 64 i.offset) := by
  have b := (StreamIndex.RISCV64.site_bounds mem).1
  exact region_contains_offset c.streamText e.streamValid i.offset
    (by change i.offset < StreamIndex.RISCV64.executableExtent; omega)

private theorem fetchStream {x y : StreamIndex.RISCV64.Encoding}
    (same : StreamIndex.RISCV64.Encoding.fetchResult x = StreamIndex.RISCV64.Encoding.fetchResult y) :
    x = y := by
  cases x <;> cases y <;> simp_all [StreamIndex.RISCV64.Encoding.fetchResult]

theorem peerInside (e : Entry c p s) {i : PeerAt.RISCV64.Site}
    (mem : i ∈ PeerAt.RISCV64.sites) :
    c.peerText.Contains (peerEntry c.base + BitVec.ofNat 64 i.offset) := by
  have b := (PeerAt.RISCV64.site_bounds mem).1
  exact region_contains_offset c.peerText e.peerValid i.offset
    (by change i.offset < PeerAt.RISCV64.executableExtent; omega)

private theorem fetchPeer {x y : PeerAt.RISCV64.Encoding}
    (same : PeerAt.RISCV64.Encoding.fetchResult x = PeerAt.RISCV64.Encoding.fetchResult y) :
    x = y := by
  cases x <;> cases y <;> simp_all [PeerAt.RISCV64.Encoding.fetchResult]

private theorem fetchWrapper {x y : QEvent.RISCV64.Encoding}
    (same : QEvent.RISCV64.Encoding.fetchResult x = QEvent.RISCV64.Encoding.fetchResult y) : x = y := by
  cases x <;> cases y <;> simp_all [QEvent.RISCV64.Encoding.fetchResult]

theorem Step.unique {a : Machine} (e : Entry c p a) {o : Observation}
    {o' : Observation} (left : Step c.base s t o) (right : Step c.base s u o') : t = u := by
  cases left with
  | wrapper i pc fetch decode retire =>
    cases right with
    | wrapper j pc' fetch' decode' retire' =>
      have encoding : (siteAt i).encoding = (siteAt j).encoding := by
        have same := (EStateM.Result.ok.inj (fetch.symm.trans fetch')).1
        exact fetchWrapper same
      rw [encoding] at decode retire
      have inst := (EStateM.Result.ok.inj (decode.symm.trans decode')).1
      rw [inst] at retire
      exact (EStateM.Result.ok.inj (retire.symm.trans retire')).2
    | stream h =>
      obtain ⟨j,hj,_,here,_⟩ := h.site
      exact False.elim (e.textStream _ (wrapperInside e i) _ (streamInside e hj)
        (congrArg p.physical (Option.some.inj (pc.symm.trans here))))
    | peer h =>
      obtain ⟨j,hj,_,here,_⟩ := h.site
      exact False.elim (e.textPeer _ (wrapperInside e i) _ (peerInside e hj)
        (congrArg p.physical (Option.some.inj (pc.symm.trans here))))
  | stream h =>
    obtain ⟨i,hi,_,pc,fetch,decode,retire,_⟩ := h.site
    cases right with
    | wrapper j pc' _ _ _ =>
      exact False.elim (e.textStream _ (wrapperInside e j) _ (streamInside e hi)
        (congrArg p.physical (Option.some.inj (pc'.symm.trans pc))))
    | stream h' =>
      obtain ⟨j,_,_,_,fetch',decode',retire',_⟩ := h'.site
      have encoding := fetchStream (EStateM.Result.ok.inj (fetch.symm.trans fetch')).1
      rw [encoding] at decode retire
      have inst := (EStateM.Result.ok.inj (decode.symm.trans decode')).1
      rw [inst] at retire
      exact (EStateM.Result.ok.inj (retire.symm.trans retire')).2

    | peer h' =>
      obtain ⟨j,hj,_,here,_⟩ := h'.site
      exact False.elim (e.streamPeer _ (streamInside e hi) _ (peerInside e hj)
        (congrArg p.physical (Option.some.inj (pc.symm.trans here))))
  | peer h =>
    obtain ⟨i,hi,_,pc,fetch,decode,retire,_⟩ := h.site
    cases right with
    | wrapper j pc' _ _ _ =>
      exact False.elim (e.textPeer _ (wrapperInside e j) _ (peerInside e hi)
        (congrArg p.physical (Option.some.inj (pc'.symm.trans pc))))
    | peer h' =>
      obtain ⟨j,_,_,_,fetch',decode',retire',_⟩ := h'.site
      have encoding := fetchPeer (EStateM.Result.ok.inj (fetch.symm.trans fetch')).1
      rw [encoding] at decode retire
      have inst := (EStateM.Result.ok.inj (decode.symm.trans decode')).1
      rw [inst] at retire
      exact (EStateM.Result.ok.inj (retire.symm.trans retire')).2

    | stream h' =>
      obtain ⟨j,hj,_,here,_⟩ := h'.site
      exact False.elim (e.streamPeer _ (streamInside e hj) _ (peerInside e hi)
        (congrArg p.physical (Option.some.inj (here.symm.trans pc))))

theorem Retires.unique {a : Machine} (e : Entry c p a) {events : List Observation}
    (left : Retires c.base events s t) (right : Retires c.base events s u) : t = u := by
  induction left generalizing u with
  | done => cases right; rfl
  | next step _ ih =>
    cases right with
    | next other tail =>
      cases step.unique e other
      exact ih tail

theorem Retires.away {a : Machine} (e : Entry c p a) {events : List Observation}
    (run : Retires c.base events s t) : ∀ o ∈ events, o.pc ≠ c.returnPC := by
  induction run with
  | done => simp
  | next step _ ih =>
    intro o mem
    rcases List.mem_cons.mp mem with rfl | later
    · cases step with
      | wrapper i _ _ _ _ =>
        change sitePC c.base i ≠ _
        intro eq
        exact e.returnAway.1 (eq ▸ wrapperInside e i)
      | stream h =>
        obtain ⟨j,hj,_,_,_,_,_,rfl⟩ := h.site
        change streamEntry c.base + BitVec.ofNat 64 j.offset ≠ _
        intro eq
        exact e.returnAway.2.1 (eq ▸ streamInside e hj)
      | peer h =>
        obtain ⟨j,hj,_,_,_,_,_,rfl⟩ := h.site
        change peerEntry c.base + BitVec.ofNat 64 j.offset ≠ _
        intro eq
        exact e.returnAway.2.2 (eq ▸ peerInside e hj)
    · exact ih o later

theorem bound (c : Call) : (fullTrace c).length = 48 := by
  simp [fullTrace, StreamIndex.RISCV64.trace, StreamIndex.RISCV64.path,
    PeerAt.RISCV64.trace, PeerAt.RISCV64.path]

end Libp2p.GossipInReady.RISCV64
