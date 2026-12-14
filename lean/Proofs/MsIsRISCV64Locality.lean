import Proofs.MsIsRISCV64Boundary
import Proofs.QEventRISCV64Support
import Proofs.QEventRISCV64Interleavings

namespace Libp2p.MsIs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites patchWord mappedBytes_peers patchWord_commute_peers
  region_contains_offset view_patch_peer patchByte)
open WakeAt.RISCV64 (input_vmem_from_RAM)

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def ClosedStep (c : Call) (p : Placement) (i : Fin 24) (s t : Machine) : Prop :=
  observed c i s = wrapperEvent c i ∧
    ∀ writes : List Peer, (∀ w ∈ writes, PeerSafe c p w.1) →
      fetchedStep c.base i (applyPeerWrites s writes) (applyPeerWrites t writes)

theorem observed_peers (c : Call) (i : Fin 24) (s : Machine) (writes : List Peer) :
    observed c i (applyPeerWrites s writes) = observed c i s := by
  simp only [observed, applyPeerWrites_regs]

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
  have keep (r : Region) (listed : r ∈ c.code) (i : Nat) (fits : i < r.size) :
      (p.view (applyPeerWrites t writes)).byteAt (r.base + BitVec.ofNat 64 i) =
        (p.view t).byteAt (r.base + BitVec.ofNat 64 i) := by
    have member : r ∈ c.protected := List.mem_append_left _ (List.mem_append_left _ listed)
    have placed := region_contains_offset _ (entry.valid r member) i fits
    exact view_peers p t writes _ (fun w mem => (safe w mem).2 r member _ placed)
  constructor
  · intro i hi
    have size : i < c.text.size := by rw [image_length] at hi; change i < 70; omega
    exact (keep c.text (by simp [Call.code]) i size).trans (load.wrapper i hi)
  · intro i hi
    have limit : ByteComparison.RISCV64.image.length ≤ c.compareText.size := by
      change ByteComparison.RISCV64.image.length ≤ ByteComparison.RISCV64.executableExtent
      decide +kernel
    exact (keep c.compareText (by simp [Call.code]) i (Nat.lt_of_lt_of_le hi limit)).trans
      (load.compare i hi)
  · intro i hi
    have limit : ByteEquality.RISCV64.image.length ≤ c.equalText.size := by
      change ByteEquality.RISCV64.image.length ≤ ByteEquality.RISCV64.executableExtent
      decide +kernel
    exact (keep c.equalText (by simp [Call.code]) i (Nat.lt_of_lt_of_le hi limit)).trans
      (load.equal i hi)

theorem prepare_read {base : Address} {i : Fin 24} {s : Machine} {r : Register} (notNext : r ≠ .nextPC) :
    (prepare base i s).regs.get? r = s.regs.get? r :=
  read_put_other _ _ _ _ notNext

theorem preparePeers (base : Address) (i : Fin 24) (t : Machine) (writes : List Peer) :
    (prepare base i (applyPeerWrites t writes)).regs = (prepare base i t).regs := by
  simp only [prepare, put_peers, applyPeerWrites_regs]

theorem ClosedStep.writeRegister {c : Call} {p : Placement} {s t : Machine}
    (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t) (i : Fin 24)
    (pc : t.regs.get? .PC = some (sitePC c.base i)) (dst : Register) (value : RegisterType dst)
    (noNext : .nextPC ≠ dst) (obs : observed c i t = wrapperEvent c i)
    (effect : ∀ m, m.regs = (prepare c.base i t).regs →
      (QEvent.RISCV64.executeScalar (siteAt i).scalar).run m = .ok (.Retire_Success ()) (put m dst value)) :
    ClosedStep c p i t (advanceRegister c.base i t dst value) := by
  refine ⟨obs, ?_⟩
  intro writes safe
  let u := applyPeerWrites t writes
  have still := stable.trans (Stable.peers t writes (fun a mem => (safe a mem).1))
  have loaded' := loaded.peers e writes safe
  have here : u.regs.get? .PC = some (sitePC c.base i) := by simpa only [u, applyPeerWrites_regs] using pc
  have ran := (e.ready still loaded' i here).write_register dst value noNext
    (effect (prepare c.base i u) (preparePeers _ _ _ _))
  simpa only [advanceRegister, prepare, u, put_peers] using ran

theorem ClosedStep.load {c : Call} {p : Placement} {s t : Machine}
    (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t) (i : Fin 24)
    (pc : t.regs.get? .PC = some (sitePC c.base i)) (reg : Register) (value : Address)
    (toReg : Address → RegisterType reg) (noNext : .nextPC ≠ reg)
    (src dst : regidx) (disp : BitVec 12) (shape : (siteAt i).scalar = .LOAD (disp, src, dst, false, 8))
    (pointer address : Address) (effective : pointer + disp.signExtend 64 = address)
    (allowed : c.readable address) (aligned : address.toNat % 8 = 0)
    (data : mappedBytes (p.view t) address 8 = value)
    (loan : ∃ r ∈ c.protected, Span r address 8)
    (readReg : ∀ m : Machine, m.regs = (prepare c.base i t).regs → (rX_bits src).run m = .ok pointer m)
    (writeReg : ∀ m : Machine, (wX_bits dst value).run m = .ok () (put m reg (toReg value)))
    (obs : observed c i t = wrapperEvent c i) :
    ClosedStep c p i t (advanceRegister c.base i t reg (toReg value)) := by
  refine ⟨obs, ?_⟩
  intro writes safe
  let u := applyPeerWrites t writes
  let m := prepare c.base i u
  have stable' := stable.trans (Stable.peers t writes (fun w mem => (safe w mem).1))
  have stableM := stable'.put .nextPC (sequential c.base i) rfl
  have loaded' := loaded.peers e writes safe
  have pc' : u.regs.get? .PC = some (sitePC c.base i) := by simpa only [u, applyPeerWrites_regs] using pc
  have physical := (e.read m stableM address allowed).ordinary
  have user := e.userRAM m stableM
  obtain ⟨status, atStatus, mp⟩ := user.mstatus
  obtain ⟨mode, trans⟩ := user.translation
  have access := input_vmem_from_RAM status mode atStatus mp user.user trans physical aligned src
    (readReg m (preparePeers _ _ _ _)) effective (e.unmasked m stableM address)
  obtain ⟨region, member, span⟩ := loan
  have apart : ∀ w ∈ writes, ∀ j < 8, p.physical (address + BitVec.ofNat 64 j) ≠ w.1 :=
    fun w inside j hj => (safe w inside).2 region member _ (span j hj)
  have cell : mappedBytes (p.view m) address 8 = value := by
    change mappedBytes (p.view (applyPeerWrites t writes)) address 8 = _
    rw [mappedBytes_peers p t _ 8 writes apart]
    exact data
  rw [cell] at access
  have semantics : (QEvent.RISCV64.executeScalar (siteAt i).scalar).run m =
      .ok (.Retire_Success ()) (put m reg (toReg value)) := by
    rw [shape]
    exact QEvent.RISCV64.execute_load m disp src dst value _ (writeReg m) access
  have ran := (e.ready stable' loaded' i pc').write_register reg _ noNext semantics
  simpa only [advanceRegister, prepare, u, put_peers] using ran

theorem ClosedStep.store {c : Call} {p : Placement} {s t : Machine}
    (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t) (i : Fin 24)
    (pc : t.regs.get? .PC = some (sitePC c.base i))
    (src dst : regidx) (disp : BitVec 12) (shape : (siteAt i).scalar = .STORE (disp, src, dst, 8))
    (pointer address : Address) (effective : pointer + disp.signExtend 64 = address)
    (allowed : c.writable address) (aligned : address.toNat % 8 = 0) (word : Address)
    (readDst : ∀ m : Machine, m.regs = (prepare c.base i t).regs → (rX_bits dst).run m = .ok pointer m)
    (readSrc : ∀ m : Machine, m.regs = (prepare c.base i t).regs → (rX_bits src).run m = .ok word m)
    (obs : observed c i t = wrapperEvent c i) :
    ClosedStep c p i t (storeAdvanced p c.base i t address word) := by
  refine ⟨obs, ?_⟩
  intro writes safe
  let u := applyPeerWrites t writes
  let m := prepare c.base i u
  have stable' := stable.trans (Stable.peers t writes (fun w mem => (safe w mem).1))
  have stableM := stable'.put .nextPC (sequential c.base i) rfl
  have loaded' := loaded.peers e writes safe
  have pc' : u.regs.get? .PC = some (sitePC c.base i) := by simpa only [u, applyPeerWrites_regs] using pc
  have registers : m.regs = (prepare c.base i t).regs := preparePeers _ _ _ _
  have write := QEvent.RISCV64.output_vmem (value := word) disp effective (e.write m stableM address allowed)
    aligned (readDst m registers)
  have effect : (QEvent.RISCV64.executeScalar (siteAt i).scalar).run m =
      .ok (.Retire_Success ()) (patchWord m (p.physical address) word) := by
    rw [shape]
    exact QEvent.RISCV64.execute_store_value m _ word src dst disp (readSrc m registers) write
  have next : (patchWord m (p.physical address) word).regs.get? .nextPC = some (sequential c.base i) :=
    read_put _ _ _
  have ran := (e.ready stable' loaded' i pc').retire effect _ next
  have apart : ∀ z ∈ writes, ∀ j < 8, z.1 ≠ p.physical address + BitVec.ofNat 64 j := by
    intro z member j hj
    rw [← e.contiguous address allowed j hj]
    rcases e.writableSpan allowed with frame | state
    · exact ((safe z member).2 c.frame (by simp [Call.protected]) _ (frame j hj)).symm
    · exact ((safe z member).2 c.outputRegion (by simp [Call.protected]) _ (state j hj)).symm
  simpa only [u, m, storeAdvanced, prepare, put_peers, patchWord_commute_peers _ _ _ writes apart] using ran

end Libp2p.MsIs.RISCV64
