import Proofs.AppStreamRISCV64Boundary
import Proofs.HandleRISCV64Interleavings

noncomputable section

namespace Libp2p.AppStream.RISCV64

set_option linter.unusedSectionVars false

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open VarintLength.RISCV64 (patchByte patchWord applyPeerWrites applyPeerWrites_regs put_peers
  patchWord_commute_peers mappedBytes_peers view_patch_peer region_contains_offset)

variable [placement : Placement] [inner : Stream.RISCV64.Placement]

theorem ClosedStep.serial {c : Call} {p : Mapping} {i : Fin 23} {slot : Nat} {s t : Machine}
    (edge : ClosedStep c p slot i s t) : fetchedStep c.base i s t := edge.2 [] (by simp)

omit placement in
theorem Stable.peers {p : Mapping} (s : Machine) (writes : List Peer)
    (ordinary : ∀ w ∈ writes, p.ordinary w.1) : Stable p s (applyPeerWrites s writes) := by
  induction writes generalizing s with
  | nil => exact Stable.refl p s
  | cons w rest ih =>
    have head := ordinary w (by simp)
    have tail : ∀ v ∈ rest, p.ordinary v.1 := by intro v mem; exact ordinary v (by simp [mem])
    change Stable p s (applyPeerWrites (patchByte s w.1 w.2) rest)
    have step : Stable p s (patchByte s w.1 w.2) :=
      ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, RAMFrame.insert head w.2⟩
    exact step.trans (ih _ tail)

theorem Loaded.peers {c : Call} {p : Mapping} {s t : Machine} (b : Boundary c p s)
    (loaded : Loaded c p t) (writes : List Peer) (safe : ∀ w ∈ writes, PeerSafe c p w.1) :
    Loaded c p (applyPeerWrites t writes) := by
  induction writes generalizing t with
  | nil => exact loaded
  | cons w rest ih =>
    have head := safe w (by simp)
    have tail : ∀ v ∈ rest, PeerSafe c p v.1 := by intro v mem; exact safe v (by simp [mem])
    change Loaded c p (applyPeerWrites (patchByte t w.1 w.2) rest)
    apply ih ?_ tail
    constructor
    · intro i hi
      have span := region_contains_offset _ b.textValid i (by rw [image_length] at hi; change i < 64; omega)
      rw [view_patch_peer p t w.1 _ w.2 (head.2 c.text (by simp [Call.loans]) _ span)]
      exact loaded.wrapper i hi
    · intro i hi
      have length : Stream.RISCV64.image.length = 38 := Stream.RISCV64.image_length
      have span : c.streamText.Contains (leaf c.base + BitVec.ofNat 64 i) :=
        region_contains_offset _ b.streamTextValid i (by rw [length] at hi; change i < 40; omega)
      rw [view_patch_peer p t w.1 _ w.2 (head.2 c.streamText (by simp [Call.loans]) _ span)]
      exact loaded.stream i hi
    · intro i hi
      have size : Slot.RISCV64.image.length ≤ Slot.RISCV64.executableExtent := by decide +kernel
      have span : c.slotText.Contains (Stream.RISCV64.leaf (leaf c.base) + BitVec.ofNat 64 i) :=
        region_contains_offset _ b.slotTextValid i (by change i < Slot.RISCV64.executableExtent; omega)
      rw [view_patch_peer p t w.1 _ w.2 (head.2 c.slotText (by simp [Call.loans]) _ span)]
      exact loaded.slot i hi

theorem prepare_peers (base : Address) (i : Fin 23) (t : Machine) (writes : List Peer) :
    prepare base i (applyPeerWrites t writes) = applyPeerWrites (prepare base i t) writes := by
  simp only [prepare, put_peers]

theorem advance_peers (base : Address) (i : Fin 23) (t : Machine) (reg : Register)
    (value : RegisterType reg) (writes : List Peer) :
    advanceRegister base i (applyPeerWrites t writes) reg value =
      applyPeerWrites (advanceRegister base i t reg value) writes := by
  simp only [advanceRegister, prepare_peers, put_peers]

theorem store_peers {c : Call} {p : Mapping} {s : Machine} (b : Boundary c p s)
    (t : Machine) (i : Fin 23) (a value : Address) (inside : c.frameWord a) (writes : List Peer)
    (safe : ∀ w ∈ writes, PeerSafe c p w.1) :
    storeAdvanced p c.base i (applyPeerWrites t writes) a value =
      applyPeerWrites (storeAdvanced p c.base i t a value) writes := by
  unfold storeAdvanced
  rw [prepare_peers, patchWord_commute_peers]
  · exact put_peers _ .PC _ _
  intro w present j hj clash
  exact (safe w present).2 c.wholeFrame (by simp [Call.loans]) _ (b.frameSpan inside j hj)
    ((b.contiguous _ (.inl inside) j hj).trans clash.symm)

theorem Boundary.peerReady {c : Call} {p : Mapping} {s t : Machine} (b : Boundary c p s)
    (st : Stable p s t) (loaded : Loaded c p t) (i : Fin 23)
    (atPC : t.regs.get? .PC = some (sitePC c.base i))
    (writes : List Peer) (safe : ∀ w ∈ writes, PeerSafe c p w.1) :
    Stable p s (applyPeerWrites t writes) ∧ Loaded c p (applyPeerWrites t writes) ∧
      FetchContext (p.view (applyPeerWrites t writes)) (applyPeerWrites t writes) c.base i := by
  have stable := st.trans (Stable.peers t writes (fun w present => (safe w present).1))
  have image := loaded.peers b writes safe
  exact ⟨stable, image, b.ready stable image i (by simpa only [applyPeerWrites_regs] using atPC)⟩

theorem Boundary.closeRegister {slot : Nat} {c : Call} {p : Mapping} {s t : Machine} (b : Boundary c p s)
    (st : Stable p s t) (loaded : Loaded c p t) (i : Fin 23)
    (atPC : t.regs.get? .PC = some (sitePC c.base i)) (reg : Register) (value : RegisterType reg)
    (observes : observed c.base i t = wrapperEvent c slot i)
    (handler : ∀ u, u.regs = t.regs → ∀ mapping,
      FetchContext mapping u c.base i → fetchedStep c.base i u (advanceRegister c.base i u reg value)) :
    ClosedStep c p slot i t (advanceRegister c.base i t reg value) := by
  refine ⟨observes, ?_⟩
  intro writes safe
  rw [← advance_peers]
  exact handler _ (applyPeerWrites_regs _ _) _ (b.peerReady st loaded i atPC writes safe).2.2

theorem Boundary.closeStore {slot : Nat} {c : Call} {p : Mapping} {s t : Machine} (b : Boundary c p s)
    (st : Stable p s t) (loaded : Loaded c p t) (i : Fin 23)
    (atPC : t.regs.get? .PC = some (sitePC c.base i))
    (src : regidx) (imm : BitVec 12) (value a : Address) (frame : c.frameWord a)
    (instruction : (siteAt i).scalar = .STORE (imm, src, r 2, 8))
    (carrier : ∀ m, m.regs = (prepare c.base i t).regs → (rX_bits src).run m = .ok value m)
    (stack : t.regs.get? .x2 = some c.frameBase)
    (effective : c.frameBase + imm.signExtend 64 = a)
    (aligned : a.toNat % 8 = 0) (observes : observed c.base i t = wrapperEvent c slot i) :
    ClosedStep c p slot i t (storeAdvanced p c.base i t a value) := by
  refine ⟨observes, ?_⟩
  intro writes safe
  obtain ⟨stable, image, ready⟩ := b.peerReady st loaded i atPC writes safe
  rw [← store_peers b t i a value frame writes safe]
  exact (b.store stable image i ready.pc src imm value a instruction
    (carrier _ (by rw [prepare_peers, applyPeerWrites_regs]))
    (by simpa only [applyPeerWrites_regs] using stack) effective frame aligned).1

theorem Boundary.closeLoad {slot : Nat} {c : Call} {p : Mapping} {s t : Machine} (b : Boundary c p s)
    (st : Stable p s t) (loaded : Loaded c p t) (i : Fin 23)
    (atPC : t.regs.get? .PC = some (sitePC c.base i))
    (src dst : regidx) (reg : Register) (castWord : Address → RegisterType reg)
    (imm : BitVec 12) (pointer address value : Address)
    (instruction : (siteAt i).scalar = .LOAD (imm, src, dst, false, 8))
    (carrier : ∀ m, m.regs = (prepare c.base i t).regs → (rX_bits src).run m = .ok pointer m)
    (allowed : c.readable address) (effective : pointer + imm.signExtend 64 = address)
    (aligned : address.toNat % 8 = 0)
    (word : mappedBytes (p.view t) address 8 = value) (loan : ∃ region ∈ c.loans, Span region address 8)
    (write : ∀ m value, (wX_bits dst value).run m = .ok () (put m reg (castWord value)))
    (notNext : .nextPC ≠ reg) (volatileReg : volatile reg = true)
    (observes : observed c.base i t = wrapperEvent c slot i) :
    ClosedStep c p slot i t (advanceRegister c.base i t reg (castWord value)) := by
  refine ⟨observes, ?_⟩
  intro writes safe
  obtain ⟨stable, image, ready⟩ := b.peerReady st loaded i atPC writes safe
  obtain ⟨region, member, span⟩ := loan
  have preserved := (mappedBytes_peers p t address 8 writes (fun w hw j hj =>
    (safe w hw).2 region member _ (span j hj))).trans word
  have ran := b.load stable image i ready.pc src dst reg castWord imm pointer address instruction
    (carrier _ (by rw [prepare_peers, applyPeerWrites_regs])) allowed effective aligned (write _) notNext volatileReg
  dsimp only at ran
  rw [preserved] at ran
  rw [← advance_peers]
  exact ran.1

end Libp2p.AppStream.RISCV64
