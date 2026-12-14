import Proofs.QAckedRISCV64Regions
import Proofs.QAckedRISCV64Arguments
import Proofs.QStreamOfRISCV64

namespace Libp2p.QAcked.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Handle.RISCV64 (Machine)
open QStreamOf.RISCV64 (Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable [placement : Placement] {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 48}


open VarintLength.RISCV64 (region_contains_offset)
open ShellPollSet.RISCV64 (patchWord_outside)

theorem lookupBoundary (e : Entry c p s saved) (r : Ready c p s t saved) :
    QStreamOf.RISCV64.Boundary c.leaf p t := by
  have lo : 2008 ≤ c.lookup.geometry.start := c.lookup.layout.streams.startAfterHeader
  have hi : c.lookup.geometry.start + c.lookup.geometry.count * 368 ≤ c.lookup.extent :=
    c.lookup.layout.streams.inState
  have w : Writable c c.leaf.output := .inl ⟨15,rfl⟩
  have span {q : Region} (hq : q ∈ regions c) : Span q q.base q.size :=
    fun k hk => region_contains_offset q (e.valid _ hq) k hk
  have ne : wrapCode c ≠ stackRegion c := fun eq => (by decide : 112 ≠ 128) (congrArg Region.size eq)
  refine ⟨e.valid (leafCode c) (by simp [regions]),e.valid (stateRegion c) (by simp [regions]),
    slotValid e 14,e.readable,?_,r.baseArg,r.input,r.output,slotValid e 15,slot_aligned e 15,
    ?_,?_,?_,?_,?_,?_,?_,e.calleeEven,resumeEven e,fun _ h => (leafOutside e h).1,
    e.stateAligned,slot_aligned e 14,fun u st => e.profile u (stableLookup r.st st),
    fun u st a n sizes within => e.fetch u (stableLookup r.st st) a n sizes (.inr within),
    fun u st a n g => e.read u (stableLookup r.st st) a n (lookupReads e g).1 (lookupReads e g).2,
    fun u st a n g => e.readUnmasked u (stableLookup r.st st) a n (lookupReads e g).2,
    fun u st => e.dataProfile u (stableLookup r.st st),
    fun u st => e.write u (stableLookup r.st st) _ w,e.contiguous _ w,e.ordinary _ w,
    outsideStack e (by simp [regions]) leafStack (span (by simp [regions])) 15,
    outsideStack e (by simp [regions]) (stackState e).symm (span (by simp [regions])) 15,
    slots e 14 15 (by decide),outsideStack e (by simp [regions]) ne (resumeSpan e) 15⟩
  · intro k hk
    change p.readable (c.frame + BitVec.ofNat 64 112 + BitVec.ofNat 64 k)
    rw [address_offset]
    exact e.stackReadable _ (by omega)
  · exact (sameData r.mem p _ 8).trans (read_slot e 14 _ _)
  · exact (fieldRead e (off:=1320) (n:=8) (by omega) r.mem).trans e.countWord
  · exact (fieldRead e (off:=1312) (n:=8) (by omega) r.mem).trans e.startWord
  · exact (fieldRead e (off:=1488) (n:=8) (by omega) r.mem).trans e.mapWord
  · intro h
    exact (fieldRead e (c.lookup.map_fits h).1 r.mem).trans (e.indexWord h)
  · intro h
    have fit := (c.lookup.record_fits h).2.1
    exact (fieldRead e (off:=c.lookup.slot+4) (n:=4) (by omega) r.mem).trans (e.liveWord h)
  · intro h live
    have fit := (c.lookup.record_fits h).2.1
    exact (fieldRead e (off:=c.lookup.slot+16) (n:=8) (by omega) r.mem).trans (e.idWord h live)

theorem lookupImage (e : Entry c p s saved) (r : Ready c p s t saved) :
    QStreamOf.RISCV64.ImageMapped (p.view t) c.leaf.base := by
  intro k hk
  have limit : QStreamOf.RISCV64.image.length ≤ (leafCode c).size := by change _ ≤ 74; decide +kernel
  have here := region_contains_offset (leafCode c) (e.valid _ (by simp [regions])) k (Nat.lt_of_lt_of_le hk limit)
  have same := spillOther e (by simp [regions]) leafStack 13 (Nat.le_refl _) here
  rw [spillAll] at same
  have unit : Span (leafCode c) (c.leaf.base + BitVec.ofNat 64 k) 1 := by
    intro n hn
    have : n = 0 := by omega
    simpa [this] using here
  have apart := outsideStack e (by simp [regions]) leafStack unit 14 0 (by decide)
  simp at apart
  rw [← e.callee k hk]
  apply Eq.trans _ same
  change (t.mem[(p.physical (c.leaf.base + BitVec.ofNat 64 k)).toNat]?).getD 0 =
    ((stored c p s saved).mem[(p.physical (c.leaf.base + BitVec.ofNat 64 k)).toNat]?).getD 0
  rw [r.mem,withInput,patchWord_outside _ _ _ _ apart]

theorem childSafe (e : Entry c p s saved) {a : Address} (safe : PeerSafe c p a) :
    QStreamOf.RISCV64.PeerSafe c.leaf p a := by
  refine ⟨safe.1,safe.2 (leafCode c) (by simp [regions]),?_,?_,
    safe.2 (stateRegion c) (by simp [regions]),peer_apart (.inl (slot_span e 14)) safe⟩
  · intro k hk
    rw [← e.contiguous c.leaf.output (.inl ⟨15,rfl⟩) k hk]
    exact (peer_apart (.inl (slot_span e 15)) safe k hk).symm
  · intro k hk
    obtain ⟨n,hn,eq⟩ := region_member_offset (resumeSpan e k hk)
    rw [eq]
    exact safe.2 _ (by simp [regions]) n hn

theorem childPrefix (e : Entry c p s saved) {events : List Observation}
    (path : QStreamOf.RISCV64.ClosedExecution c.leaf.base c.leaf.stop
      (QStreamOf.RISCV64.PeerSafe c.leaf p) t events u) :
    Prefix c p t events u ∧ u.regs.get? .PC = some c.leaf.stop := by
  induction path with
  | done t pc => exact ⟨.nil _,pc⟩
  | next step _ ih =>
    refine ⟨.next ?_ ih.1,ih.2⟩
    intro ws safe
    have run := step ws (fun w mem => childSafe e (safe w mem))
    refine .callee ?_ run
    obtain ⟨site,mem,_,pc,_⟩ := run.site
    rw [pc]
    exact fun eq => (leafOutside e mem).2 (Option.some.inj eq)

end Libp2p.QAcked.RISCV64
