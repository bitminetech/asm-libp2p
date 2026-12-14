import Proofs.FanoutClearTopicRISCV64Finish
import Proofs.QEventRISCV64Support
import Proofs.QEventRISCV64Interleavings

noncomputable section
namespace Libp2p.FanoutClearTopic.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites patchWord mappedBytes_peers patchWord_commute_peers
  region_contains_offset view_patch_peer patchByte)

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

variable {c : Call} {p : Mapping} {s t u v : Machine} {n : Nat} {save : Fin 5 → Address}


theorem wrapperInside (e : Entry c p s) (i : Fin 39) : c.text.Contains (sitePC c.base i) := by
  have b := (site_bounds (siteAt_mem i)).1
  exact region_contains_offset c.text e.textValid (siteAt i).offset
    (by change (siteAt i).offset < executableExtent; omega)

theorem leafInside (e : Entry c p s) {i : PeerTopicAt.RISCV64.Site}
    (mem : i ∈ PeerTopicAt.RISCV64.sites) :
    c.leafText.Contains (leaf c.base + BitVec.ofNat 64 i.offset) := by
  have b := (PeerTopicAt.RISCV64.site_bounds mem).1
  exact region_contains_offset c.leafText e.leafValid i.offset
    (by change i.offset < PeerTopicAt.RISCV64.executableExtent; omega)

private theorem fetchUnique {x y : PeerTopicAt.RISCV64.Encoding}
    (same : PeerTopicAt.RISCV64.Encoding.fetchResult x = PeerTopicAt.RISCV64.Encoding.fetchResult y) :
    x = y := by
  cases x <;> cases y <;> simp_all [PeerTopicAt.RISCV64.Encoding.fetchResult]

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
    | peerTopic h =>
      obtain ⟨j,hj,_,here,_⟩ := h.site
      exact False.elim (e.textLeaf _ (wrapperInside e i) _ (leafInside e hj)
        (congrArg p.physical (Option.some.inj (pc.symm.trans here))))
  | peerTopic h =>
    obtain ⟨i,hi,_,pc,fetch,decode,retire,_⟩ := h.site
    cases right with
    | wrapper j pc' _ _ _ =>
      exact False.elim (e.textLeaf _ (wrapperInside e j) _ (leafInside e hi)
        (congrArg p.physical (Option.some.inj (pc'.symm.trans pc))))
    | peerTopic h' =>
      obtain ⟨j,_,_,_,fetch',decode',retire',_⟩ := h'.site
      have encoding := fetchUnique (EStateM.Result.ok.inj (fetch.symm.trans fetch')).1
      rw [encoding] at decode retire
      have inst := (EStateM.Result.ok.inj (decode.symm.trans decode')).1
      rw [inst] at retire
      exact (EStateM.Result.ok.inj (retire.symm.trans retire')).2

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
      | peerTopic h =>
        obtain ⟨j,hj,_,_,_,_,_,rfl⟩ := h.site
        change leaf c.base + BitVec.ofNat 64 j.offset ≠ _
        intro eq
        exact e.returnAway.2 (eq ▸ leafInside e hj)
    · exact ih o later

theorem bound (c : Call) : (fullTrace c).length ≤ 21 + 31 * c.request.peers := by
  have one (k : Nat) : (iteration c k).length ≤ 31 := by
    have size : (PeerTopicAt.RISCV64.trace c.peerTopic).length = 11 := rfl
    unfold iteration
    split <;> simp only [List.length_append,List.length_map,List.length_cons,List.length_nil,size] <;> decide
  have all (ks : List Nat) : (ks.flatMap (iteration c)).length ≤ 31 * ks.length := by
    induction ks with
    | nil => exact Nat.le_refl 0
    | cons k ks ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      have := one k
      omega
  have size := all (List.range c.request.peers)
  rw [List.length_range] at size
  simp only [fullTrace,List.length_append,List.length_map,List.length_cons,List.length_nil]
  omega

end Libp2p.FanoutClearTopic.RISCV64
