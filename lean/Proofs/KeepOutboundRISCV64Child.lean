import Proofs.KeepOutboundRISCV64Regions
import Proofs.KeepOutboundRISCV64Jump

namespace Libp2p.KeepOutbound.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Reference.KeepOutbound
open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 83}


variable {q : Cursor} {ps : List Peer} {v : Peer} {d : Fin 3} {k : Nat}
abbrev child (c : Call) (d : Fin 3) := c.leaf (resumePC c d)

structure Facts (c : Call) (p : Mapping) (t : Machine) (d : Fin 3) (k : Nat) (v : Peer) : Prop where
  inside : k < c.input.peers.length
  member : v ∈ c.input.peers
  ix : (child c d).index p t = N k
  cell : (child c d).listCell p t = c.cell k
  peer : (child c d).peer p t = v.setWidth 64
  start : (child c d).start p t = c.start
  count : (child c d).count p t = c.count
  flags : (child c d).flags p t = c.flags v
  size : (word p t c.state).toNat = c.extent
  result : (child c d).result p t = ListOutbound.outcome (c.input.outbound v)

theorem facts (e : Entry c p s saved) (h : Data c p s saved ps t) (d : Fin 3)
    (index : word p t (c.slot 14) = N k) (known : ps[k]? = some v) :
    Facts c p t d k v := by
  have hv := h.perm.subset (List.mem_of_getElem? known)
  have hk := (List.getElem?_eq_some_iff.mp known).choose
  rw [h.perm.length_eq] at hk
  have low : 2008 ≤ c.start.toNat := e.layout.offsetAfterHeader
  have high := e.layout.tableFits
  have ix : (child c d).index p t = N k := index
  have cell : (child c d).listCell p t = c.cell k := by
    rw [ListOutbound.RISCV64.Call.listCell,ix,BitVec.shiftLeft_eq_mul_twoPow,Call.cell,BitVec.ofNat_mul]
    change c.array + N k * 4 = c.array + 4 * N k
    rw [BitVec.mul_comm (N k)]
  have peer : (child c d).peer p t = v.setWidth 64 := by
    rw [ListOutbound.RISCV64.Call.peer,cell,h.contents _ _ known]
  have start : (child c d).start p t = c.start := (h.outside.node e (tableSpan e)).trans e.table
  have flags : (child c d).flags p t = c.flags v := by
    rw [ListOutbound.RISCV64.Call.flags,start,peer];rfl
  refine ⟨hk,hv,ix,cell,peer,start,?_,flags,?_,?_⟩
  · change (word p t (c.state+1328+8)).toNat = c.count
    have fit : Span (stateRegion c) (c.state+1328+8) 8 := by
      rw [BitVec.add_assoc]
      exact bytes_span (e.valid _ (by simp [regions])) 1336 8 (by change 1336+8 ≤ c.extent;omega)
    rw [h.outside.node e fit,e.peerCount]
  · have fit : Span (stateRegion c) c.state 8 :=
      fun i hi => VarintLength.RISCV64.region_contains_offset _ (e.valid _ (by simp [regions])) i
        (by change i < c.extent;omega)
    rw [h.outside.node e fit,e.total]
  · rw [ListOutbound.RISCV64.Call.result,flags]
    change ListOutbound.outcome (ListOutbound.outbound (word p t _)) = _
    rw [h.outside.node e (flagsSpan e hv),e.directions v hv]

theorem resumeSpan (e : Entry c p s saved) (d : Fin 3) : Span (wrapCode c) (resumePC c d) 2 := by
  have bd := (site_bounds (show siteAt (resumeSite d) ∈ sites from List.getElem_mem (resumeSite d).isLt)).1
  exact bytes_span (e.valid _ (by simp [regions])) (siteAt (resumeSite d)).offset 2
    (by change _ ≤ executableExtent; omega)

theorem leafOutside (e : Entry c p s saved) (d : Fin 3) {site : ListOutbound.RISCV64.Site}
    (mem : site ∈ ListOutbound.RISCV64.sites) :
    outboundBase c.base + N site.offset ≠ resumePC c d ∧
    outboundBase c.base + N site.offset ≠ c.stop := by
  have small := (ListOutbound.RISCV64.site_bounds mem).1
  have bound : site.offset < (leafCode c).size := by change site.offset < 38; change site.offset+4 ≤ 38 at small;omega
  have neq : leafCode c ≠ stopRegion c := fun eq => (by decide : 38 ≠ 2) (congrArg Region.size eq)
  have bd := (site_bounds (show siteAt (resumeSite d) ∈ sites from List.getElem_mem (resumeSite d).isLt)).1
  have x := e.virtSeparate _ (by simp [regions]) _ (by simp [regions]) leafWrap site.offset bound
    (siteAt (resumeSite d)).offset (by change _ < executableExtent;omega)
  have y := e.virtSeparate _ (by simp [regions]) _ (by simp [regions]) neq site.offset bound
    0 (by change 0 < 2;decide)
  exact ⟨x,by simpa [byteIn,stopRegion,leafCode,N] using y⟩

theorem Facts.granted (h : Facts c p t d k v) (e : Entry c p s saved) {a : Address} {n : Nat}
    (r : ListOutbound.RISCV64.Readable (child c d) p t a n) :
    (n = 4 ∨ n = 8) ∧ Readable c a n ∧ Apart p a (c.slot 15) 8 := by
  rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨.inr rfl,.inl (slot_span e 14),slots e 14 15 (by decide)⟩
  · rw [h.cell]
    exact ⟨.inl rfl,.inr (.inr (.inr (cellSpan e h.inside))),
      outsideStack e (by simp [regions]) arrayStack (cellFit e h.inside) 15⟩
  · exact ⟨.inr rfl,.inr (.inl (tableSpan e)),
      outsideStack e (by simp [regions]) (stackState e).symm (tableSpan e) 15⟩
  · rw [h.flags]
    exact ⟨.inr rfl,.inr (.inl (flagsSpan e h.member)),
      outsideStack e (by simp [regions]) (stackState e).symm (flagsSpan e h.member) 15⟩

end Libp2p.KeepOutbound.RISCV64
