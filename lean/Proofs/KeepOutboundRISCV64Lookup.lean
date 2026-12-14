import Proofs.KeepOutboundRISCV64Child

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

open VarintLength.RISCV64 (region_contains_offset)

theorem lookupBoundary (e : Entry c p s saved) (h : Facts c p t d k v) (st : Stable p s t) :
    ListOutbound.RISCV64.Boundary (child c d) p t := by
  have w : Writable c (c.slot 15) := ⟨15,rfl⟩
  have span {r : Region} (hr : r ∈ regions c) : Span r r.base r.size :=
    fun l hl => region_contains_offset r (e.valid _ hr) l hl
  have ne : wrapCode c ≠ stackRegion c := fun eq => (by decide : 202 ≠ 128) (congrArg Region.size eq)
  refine ⟨?_,h.size,e.valid (leafCode c) (by simp [regions]),e.valid (arrayRegion c) (by simp [regions]),
    e.arrayAligned,e.valid (stateRegion c) (by simp [regions]),e.readable,slotValid e 14,slotValid e 15,
    e.calleeEven,site_even e _,fun _ mem => (leafOutside e d mem).1,e.stateAligned,slot_aligned e 14,
    slot_aligned e 15,fun u hu => e.profile u (stableLookup st hu),
    fun u hu a n sizes within => e.fetch u (stableLookup st hu) a n sizes (.inr within),
    fun u hu a n g => e.read u (stableLookup st hu) a n (h.granted e g).1 (h.granted e g).2.1,
    fun u hu a n g => e.readUnmasked u (stableLookup st hu) a n (h.granted e g).2.1,
    fun u hu => e.dataProfile u (stableLookup st hu),
    fun u hu => e.write u (stableLookup st hu) _ w,e.contiguous _ w,e.ordinary _ w,
    outsideStack e (by simp [regions]) leafStack (span (by simp [regions])) 15,
    fun _ _ g => (h.granted e g).2.2,
    outsideStack e (by simp [regions]) (stackState e).symm (span (by simp [regions])) 15,
    outsideStack e (by simp [regions]) ne (resumeSpan e d) 15⟩
  rw [h.start,h.count,h.ix,h.peer]
  have small := e.small
  have hk := h.inside
  refine ⟨?_,?_,e.layout,?_,?_⟩
  · change c.input.peers.length ≤ 65536;omega
  · change 4 * c.input.peers.length ≤ 262144;omega
  · rw [N_val (by omega)];exact hk
  · simp only [BitVec.toNat_setWidth];have := v.isLt;rw [Nat.mod_eq_of_lt (by omega)];exact e.peers v h.member

theorem childSafe (e : Entry c p s saved) (h : Facts c p t d k v) {a : Address} (safe : PeerSafe c p a) :
    ListOutbound.RISCV64.PeerSafe (child c d) p t a := by
  refine ⟨safe.1,safe.2 (leafCode c) (by simp [regions]),
    fun _ _ rd => peer_apart (h.granted e rd).2.1 safe,?_,?_,safe.2 (stateRegion c) (by simp [regions])⟩
  · intro l hl
    change a ≠ p.physical (c.slot 15) + N l
    rw [← e.contiguous (c.slot 15) ⟨15,rfl⟩ l hl]
    exact (peer_apart (.inl (slot_span e 15)) safe l hl).symm
  · intro l hl
    obtain ⟨n,hn,eq⟩ := region_member_offset (resumeSpan e d l hl)
    change p.physical (resumePC c d + N l) ≠ a
    rw [eq]
    exact safe.2 _ (by simp [regions]) n hn

theorem childPrefix (e : Entry c p s saved) (h : Facts c p t d k v)
    {events : List ListOutbound.RISCV64.Observation} {m : Machine}
    (path : ListOutbound.RISCV64.ClosedExecution (outboundBase c.base) (resumePC c d)
      (ListOutbound.RISCV64.PeerSafe (child c d) p t) m events u) :
    Prefix c p m (events.map (childEvent c)) u ∧ u.regs.get? .PC = some (resumePC c d) := by
  induction path with
  | done m pc => exact ⟨.nil _,pc⟩
  | next step _ ih =>
    refine ⟨.next ?_ ih.1,ih.2⟩
    intro ws safe
    have run := step ws (fun w mem => childSafe e h (safe w mem))
    refine .callee ?_ run
    obtain ⟨site,mem,_,pc,_⟩ := run.site
    rw [pc]
    exact fun eq => (leafOutside e d mem).2 (Option.some.inj eq)

end Libp2p.KeepOutbound.RISCV64
