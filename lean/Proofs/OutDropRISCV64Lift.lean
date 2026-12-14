import Proofs.CopyRISCV64TraceBounds
import Proofs.CopyRISCV64Schedule
import Proofs.OutDropRISCV64Snapshot

noncomputable section

namespace Libp2p.OutDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (region_contains_offset patchWord applyPeerWrites)
open MplexHeader.RISCV64 (physicalApart)

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Placement} {s t u : Machine} {i j : Fin 30}

theorem copyInputInside (e : Entry c p s) (r : Region) (member : r ∈ c.copyInputs)
    {a : Address} (inside : r.Contains a) : c.frame.Contains a ∨ c.buffer.Contains a := by
  simp only [Call.copyInputs, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · left
    rw [show c.slot 0 = c.frameBase by simp [Call.slot]] at inside
    exact ⟨inside.1, Nat.lt_of_lt_of_le inside.2 (Nat.add_le_add_left (by decide : 48 ≤ 80) _)⟩
  · exact False.elim ((Nat.not_lt_of_ge inside.1) inside.2)
  · exact .inr (payloadInside e inside)

theorem copySafe (e : Entry c p s) (valid : accepts c.length c.count) {a : Address}
    (safe : PeerSafe c p a) :
    Copy.RISCV64.PeerSafe p (callee c.base) c.copyInputs c.output a := by
  refine ⟨safe.1, fun b inside => Ne.symm (safe.2 c.copyText (by simp [Call.regions]) b inside),
    ?_, fun b inside => Ne.symm (safe.2 c.buffer (by simp [Call.regions]) b
      (payloadInside e (outputInside valid inside)))⟩
  intro r member b inside
  rcases copyInputInside e r member inside with frame | buf
  · exact Ne.symm (safe.2 c.frame (by simp [Call.regions]) b frame)
  · exact Ne.symm (safe.2 c.buffer (by simp [Call.regions]) b buf)

def packet (c : Call) (k : Copy.RISCV64.Index) :=
  let pc := Copy.RISCV64.sitePC (callee c.base) k
  (pc, VarintLength.RISCV64.granulesAt pc (Copy.RISCV64.siteAt k).encoding)

theorem liftCopy (e : Entry c p s) (valid : accepts c.length c.count)
    {ks : List Copy.RISCV64.Index} {es : List Copy.RISCV64.Event}
    (run : Copy.RISCV64.ClosedRun p (callee c.base) (resume c.base) c.copyInputs c.output ks es t u) :
    ∃ events, ClosedPath c p events t u ∧ events.map (fun o => (o.pc,o.fetch)) = ks.map (packet c) ∧
      events.flatMap Event.data = es.flatMap Prod.snd := by
  induction run with
  | stop _ => exact ⟨[], .done _, rfl, rfl⟩
  | @step k ks event es a b d edge _ ih =>
    obtain ⟨events, path', fetch, data⟩ := ih
    let item : Event := ⟨(packet c k).1, (packet c k).2, event.2⟩
    refine ⟨item :: events, .next ?_ path', ?_, ?_⟩
    · intro writes safe
      obtain ⟨actual, observation⟩ := edge.2 writes (fun w mem => copySafe e valid (safe w mem))
      have eq : item = copyEvent c k (applyPeerWrites a writes) := by
        unfold item
        rw [← observation]
        rfl
      rw [eq]
      exact .copy actual
    · rw [List.map_cons, List.map_cons, fetch]
    · rw [List.flatMap_cons, List.flatMap_cons, data]

theorem wrapperInside (e : Entry c p s) (k : Fin 30) : c.text.Contains (sitePC c.base k) := by
  have bound := (site_bounds (show siteAt k ∈ sites from List.getElem_mem k.isLt)).1
  exact region_contains_offset c.text e.textValid (siteAt k).offset (by
    change (siteAt k).offset < executableExtent
    omega)

theorem copyInside (e : Entry c p s) (k : Copy.RISCV64.Index) :
    c.copyText.Contains (Copy.RISCV64.sitePC (callee c.base) k) := by
  have span := Copy.RISCV64.site_exec_footprint (base := callee c.base) e.copyValid k
  simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using span 0 (by decide)

theorem outsideResume (e : Entry c p s) (k : Copy.RISCV64.Index) :
    Copy.RISCV64.sitePC (callee c.base) k ≠ resume c.base := by
  intro eq
  exact e.distinctText (resume c.base) (wrapperInside e 21) (eq ▸ copyInside e k)

end Libp2p.OutDrop.RISCV64
