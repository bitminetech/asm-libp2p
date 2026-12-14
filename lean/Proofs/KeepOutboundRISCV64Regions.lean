import Proofs.KeepOutboundRISCV64LoopState
import Proofs.ListOutboundRISCV64

namespace Libp2p.KeepOutbound.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement

open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 83}


open VarintLength.RISCV64 (region_contains_offset)

theorem slotValid (e : Entry c p s saved) (k : Fin 16) : (⟨c.slot k,8⟩ : Region).Valid := by
  have fit := e.valid (stackRegion c) (by simp [regions])
  change c.frame.toNat + 128 ≤ 2^64 at fit
  change (c.slot k).toNat + 8 ≤ 2^64
  have h := k.isLt
  rw [Call.slot,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : k.val*8 < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem stackState (e : Entry c p s saved) : stackRegion c ≠ stateRegion c := by
  have nd := e.regionDistinct
  simp only [regions,List.nodup_cons,List.mem_cons,not_or] at nd
  exact nd.2.2.1.1

theorem stableLookup (h : Stable p s t) (k : ListOutbound.RISCV64.Stable p t u) : Stable p s u := by
  refine h.trans ⟨⟨?_,k.1.tags,k.1.effects,k.1.cycles,k.1.choices⟩,k.2⟩
  intro r hr
  apply k.1.registers
  cases r <;> first | rfl | contradiction


open Reference.KeepOutbound
open MplexHeader.RISCV64 (mapped_equal)
variable {r : Region} {a : Address} {n : Nat}

theorem arrayState (e : Entry c p s saved) : stateRegion c ≠ arrayRegion c := by
  have nd := e.regionDistinct
  simp only [regions,List.nodup_cons,List.mem_cons,not_or] at nd
  exact nd.2.2.2.1.2.1

theorem leafStack : leafCode c ≠ stackRegion c :=
  fun eq => (by decide : 38 ≠ 128) (congrArg Region.size eq)
theorem leafWrap : leafCode c ≠ wrapCode c :=
  fun eq => (by decide : 38 ≠ 202) (congrArg Region.size eq)

theorem ApartCell (e : Entry c p s saved) (hr : r ∈ regions c)
    (ne : r ≠ arrayRegion c) (ha : r.Contains a) {l : Nat} (hl : l < c.input.peers.length)
    (k : Nat) (hk : k < 4) : p.physical a ≠ p.physical (c.cell l) + N k := by
  obtain ⟨d,hd,rfl⟩ := region_member_offset ha
  rw [← e.cellContiguous l hl k hk]
  rw [Call.cell,address_offset]
  exact e.physicalSeparate _ hr _ (by simp [regions]) ne d hd (4 * l+k)
    (by have := e.small;change 4 * l+k < 262144;omega)

theorem Outside.byte (h : Outside c p s t) (e : Entry c p s saved)
    (hr : r ∈ regions c) (ne : r ≠ stackRegion c) (na : r ≠ arrayRegion c) (ha : r.Contains a) :
    (p.view t).byteAt a = (p.view s).byteAt a := by
  have no : ¬CanChange c p (p.physical a) := by
    rintro (⟨l,k,hk,eq⟩|⟨l,hl,k,hk,eq⟩)
    · have span : Span r a 1 := by
        intro i hi;have : i = 0 := by omega
        simpa [this] using ha
      have sep := outsideStack e hr ne span l 0 (by decide) k hk
      simp at sep
      exact sep eq
    · exact ApartCell e hr na ha hl k hk eq
  change (t.mem[(p.physical a).toNat]?).getD 0 = (s.mem[(p.physical a).toNat]?).getD 0
  rw [h _ no]

theorem Outside.node (h : Outside c p s t) (e : Entry c p s saved)
    (span : Span (stateRegion c) a 8) : word p t a = word p s a :=
  mapped_equal 8 fun k hk => h.byte e (by simp [regions]) (stackState e).symm (arrayState e) (span k hk)

theorem Outside.limit (h : Outside c p s t) (e : Entry c p s saved)
    (span : Span (limitsRegion c) a 8) : word p t a = word p s a :=
  mapped_equal 8 fun k hk => h.byte e (by simp [regions])
    (fun eq => (by decide : 24 ≠ 128) (congrArg Region.size eq))
    (fun eq => (by decide : 24 ≠ 262144) (congrArg Region.size eq)) (span k hk)

theorem Outside.leaf (h : Outside c p s t) (e : Entry c p s saved) :
    ListOutbound.RISCV64.ImageMapped (p.view t) (outboundBase c.base) := by
  intro k hk
  have span : (leafCode c).Contains (outboundBase c.base + N k) :=
    region_contains_offset _ (e.valid _ (by simp [regions])) k (by
      change k < 36 at hk;change k < 38;omega)
  rw [h.byte e (by simp [regions]) leafStack
    (fun eq => (by decide : 38 ≠ 262144) (congrArg Region.size eq)) span]
  exact e.callee k hk

theorem Outside.wrap (h : Outside c p s t) (e : Entry c p s saved) :
    ImageMapped (p.view t) c.base := by
  intro k hk
  have span : (wrapCode c).Contains (c.base + N k) :=
    region_contains_offset _ (e.valid _ (by simp [regions])) k (by
      change k < 200 at hk;change k < 202;omega)
  rw [h.byte e (by simp [regions])
    (fun eq => (by decide : 202 ≠ 128) (congrArg Region.size eq))
    (fun eq => (by decide : 202 ≠ 262144) (congrArg Region.size eq)) span]
  exact e.code k hk

theorem tableSpan (e : Entry c p s saved) : Span (stateRegion c) (c.state+1328) 8 := by
  have low : 2008 ≤ c.start.toNat := e.layout.offsetAfterHeader
  have high := e.layout.tableFits
  exact bytes_span (e.valid _ (by simp [regions])) 1328 8 (by change 1328+8 ≤ c.extent;omega)

theorem flagsSpan (e : Entry c p s saved) {v : Peer} (hv : v ∈ c.input.peers) :
    Span (stateRegion c) (c.flags v) 8 := by
  have fit := PeerAt.recordFits e.layout (e.peers v hv)
  unfold PeerAt.slotOffset PeerAt.peerStride at fit
  have f : c.flags v = byteIn (stateRegion c) (c.start.toNat + v.toNat * 184 + 72) := by
    simp [Call.flags,byteIn,stateRegion,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_assoc]
  rw [f]
  exact bytes_span (e.valid _ (by simp [regions])) _ _ (by change _ ≤ c.extent;omega)

end Libp2p.KeepOutbound.RISCV64
