import Proofs.QAckedRISCV64Steps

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

theorem readable_span {a : Address} {n : Nat} (read : Readable c a n) :
    ∃ r ∈ regions c, Span r a n := by
  rcases read with h|h|h
  · exact ⟨stackRegion c,by simp [regions],h⟩
  · exact ⟨stateRegion c,by simp [regions],h⟩
  · exact ⟨ackRegion c,by simp [regions],h⟩

theorem flight_span (e : Entry c p s saved) (hit : c.lookup.result ≠ 0) :
    Span (stateRegion c) c.flight 8 :=
  bytes_span (e.valid _ (by simp [regions])) _ _ (flight_fits _ hit).1

theorem can_read (e : Entry c p s saved) {a : Address} (write : Writable c a) :
    Readable c a 8 := by
  rcases write with ⟨k,rfl⟩|⟨hit,rfl⟩
  · exact .inl (slot_span e k)
  · exact .inr (.inl (flight_span e hit))

theorem peer_apart {a : Address} {n : Nat} (read : Readable c a n)
    {w : Address} (safe : PeerSafe c p w) (k : Nat) (hk : k < n) :
    p.physical (a + BitVec.ofNat 64 k) ≠ w := by
  obtain ⟨r,hr,span⟩ := readable_span read
  obtain ⟨d,hd,eq⟩ := region_member_offset (span k hk)
  rw [eq]
  exact safe.2 r hr d hd

theorem closed_load (e : Entry c p s saved) (live : Live c p s t i)
    (src dst : GPR) (disp : BitVec 12)
    (shape : (siteAt i).scalar = .LOAD (disp, .Regidx src.idx, .Regidx dst.idx, false, 8))
    {ptr a value : Address} (pointer : src.get t ptr) (addr : ptr + disp.signExtend 64 = a)
    (grant : Readable c a 8) (align : a.toNat % 8 = 0) (cell : word p t a = value)
    (access : (eventAt c i).data = some (false,a,8)) :
    ClosedStep c p i t (advance c.base i t dst value) := by
  apply closed_register e live dst value
  · intro writes safe
    let m := prepare c.base i (applyPeerWrites t writes)
    have st : Stable p s m := stable_put (registers_peer live.stable writes safe) .nextPC _ rfl
    obtain ⟨status,mode,h1,h2,h3,h4⟩ := e.dataProfile m st
    have ram := WakeAt.RISCV64.input_vmem_from_RAM status mode h1 h2 h3 h4
      (e.read m st a 8 (.inr rfl) grant).ordinary align (.Regidx src.idx)
      (GPR.read (prepare_get (base:=c.base) (i:=i) (peer_get pointer writes)))
      (show ptr + sign_extend (m:=64) disp = a from addr) (e.readUnmasked m st a 8 grant)
    have data : mappedBytes (p.view m) a 8 = value := by
      change mappedBytes (p.view (applyPeerWrites t writes)) a 8 = _
      rw [mappedBytes_peers p t _ 8 writes (fun w h => peer_apart grant (safe w h))]
      exact cell
    rw [data] at ram
    rw [shape]
    exact QStreamOf.RISCV64.execute_load m disp _ _ value _ (dst.write m value) ram
  · intro writes
    unfold observed
    rw [shape]
    change (⟨(eventAt c i).pc, (eventAt c i).granules, dataAccess _ src.idx disp 8 false⟩ : Observation) = _
    rw [observed_word (peer_get pointer writes),addr,← access]

theorem closed_store (e : Entry c p s saved) (live : Live c p s t i)
    (src dst : GPR) (disp : BitVec 12)
    (shape : (siteAt i).scalar = .STORE (disp, .Regidx src.idx, .Regidx dst.idx, 8))
    {ptr a value : Address} (pointer : dst.get t ptr) (addr : ptr + disp.signExtend 64 = a)
    (grant : Writable c a) (align : a.toNat % 8 = 0) (val : src.get t value)
    (access : (eventAt c i).data = some (true,a,8)) :
    ClosedStep c p i t (storeAdvance p c.base i t a value) := by
  intro writes safe
  let m := prepare c.base i (applyPeerWrites t writes)
  have ready := live_peers live writes safe
  have st : Stable p s m := stable_put ready.stable .nextPC _ rfl
  have ram := QStreamOf.RISCV64.output_vmem (value:=value) disp addr (e.write m st a grant) align
    (GPR.read (prepare_get (base:=c.base) (i:=i) (peer_get pointer writes)))
  have effect : (executeScalar (siteAt i).scalar).run m =
      .ok (.Retire_Success ()) (patchWord m (p.physical a) value) := by
    rw [shape]
    exact QStreamOf.RISCV64.execute_store_value m _ value _ _ disp
      (GPR.read (prepare_get (peer_get val writes))) ram
  have fetched := (context e ready.stable ready.image i ready.pc).retire effect
    (sequential c.base i) (read_put _ _ _)
  have obs : observed c.base i (applyPeerWrites t writes) = eventAt c i := by
    unfold observed
    rw [shape]
    change (⟨(eventAt c i).pc, (eventAt c i).granules, dataAccess _ dst.idx disp 8 true⟩ : Observation) = _
    rw [observed_word (peer_get pointer writes),addr,← access]
  have apart : ∀ w ∈ writes, ∀ k < 8, w.1 ≠ p.physical a + BitVec.ofNat 64 k := by
    intro w hw k hk
    rw [← e.contiguous a grant k hk]
    exact (peer_apart (can_read e grant) (safe w hw) k hk).symm
  simpa only [m,storeAdvance,prepare,put_peers,patchWord_commute_peers _ _ _ writes apart]
    using one e ready fetched obs

end Libp2p.QAcked.RISCV64
