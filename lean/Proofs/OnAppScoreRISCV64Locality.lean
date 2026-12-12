import Proofs.OnAppScoreRISCV64Boundary

noncomputable section
namespace Libp2p.OnAppScore.RISCV64

set_option linter.unusedSimpArgs false
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open VarintLength.RISCV64 (OrdinaryWordWrite virtualWordWrite patchWord patchByte applyPeerWrites
  applyPeerWrites_regs put_peers patchWord_commute_peers mappedBytes_peers view_patch_peer region_contains_offset)
open WakeAt.RISCV64 (run_read)

variable [placement : Placement] [peerPlacement : Peer.RISCV64.Placement]

omit placement peerPlacement in
private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

omit placement peerPlacement in
private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

omit placement peerPlacement in
theorem vmem_store {t : Machine} {address physical word ptr : Address}
    (ram : OrdinaryWordWrite t address physical) (aligned : address.toNat % 8 = 0)
    (base : regidx) (off : BitVec 64)
    (read : (rX_bits base).run t = .ok ptr t) (effective : ptr + off = address) :
    (vmem_write base off 8 word (.Store .Data) false false false).run t =
      .ok (.Ok true) (patchWord t physical word) := by
  have unmasked := ram.unmasked
  have writes := virtualWordWrite ram aligned word
  simp only [EStateM.run] at read unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, read, effective, unmasked, writes,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

omit placement peerPlacement in
theorem scalar_store (s after : Machine) (word : BitVec 64) (source base : regidx) (imm : BitVec 12)
    (known : (rX_bits source).run s = .ok word s)
    (write : (vmem_write base (imm.signExtend 64) 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE imm source base 8).run s = .ok (.Retire_Success ()) after := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, known]
  erw [low, write]
  rfl

theorem Loaded.peers {c : Call} {p : Mapping} {s t : Machine} (b : Boundary c p s)
    (loaded : Loaded c p t) (writes : List PeerWrite) (safe : ∀ w ∈ writes, PeerSafe c p w.1) :
    Loaded c p (applyPeerWrites t writes) := by
  induction writes generalizing t with
  | nil => exact loaded
  | cons w rest ih =>
    have head := safe w (by simp)
    have tail : ∀ v ∈ rest, PeerSafe c p v.1 := by intro v mem; exact safe v (by simp [mem])
    change Loaded c p (applyPeerWrites (patchByte t w.1 w.2) rest)
    apply ih ?_ tail
    have same (region : Region) (member : region ∈ c.loans) (valid : region.Valid) (i : Nat)
        (fit : i < region.size) :
        (p.view (patchByte t w.1 w.2)).byteAt (region.base + BitVec.ofNat 64 i) =
          (p.view t).byteAt (region.base + BitVec.ofNat 64 i) :=
      view_patch_peer p t w.1 _ w.2 (head.2 region member _ (region_contains_offset _ valid i fit))
    constructor
    · intro i hi
      have fit : i < c.text.size := by rw [image_length] at hi; change i < 44; omega
      exact (same c.text (by simp [Call.loans]) b.textValid i fit).trans (loaded.wrapper i hi)
    · intro i hi
      have fit : i < c.peerText.size := by rw [Peer.RISCV64.image_length] at hi; change i < 72; omega
      exact (same c.peerText (by simp [Call.loans]) b.peerValid i fit).trans (loaded.peer i hi)
    · intro i hi
      have length : Slot.RISCV64.image.length ≤ Slot.RISCV64.executableExtent := by decide +kernel
      have fit : i < c.slotText.size := by change i < Slot.RISCV64.executableExtent; omega
      exact (same c.slotText (by simp [Call.loans]) b.slotValid i fit).trans (loaded.slot i hi)

omit peerPlacement in
theorem prepare_peers (base : Address) (i : Fin 17) (t : Machine) (writes : List PeerWrite) :
    prepare base i (applyPeerWrites t writes) = applyPeerWrites (prepare base i t) writes := by
  simp only [prepare, put_peers]

omit peerPlacement in
theorem advance_peers (base : Address) (i : Fin 17) (t : Machine) (reg : Register)
    (value : RegisterType reg) (writes : List PeerWrite) :
    advanceRegister base i (applyPeerWrites t writes) reg value =
      applyPeerWrites (advanceRegister base i t reg value) writes := by
  simp only [advanceRegister,prepare_peers,put_peers]

theorem store_peers {c : Call} {p : Mapping} {s : Machine} (b : Boundary c p s)
    (t : Machine) (i : Fin 17) (a value : Address) (authorized : c.writable p s a)
    (writes : List PeerWrite) (safe : ∀ w ∈ writes, PeerSafe c p w.1) :
    storeAdvanced p c.base i (applyPeerWrites t writes) a value =
      applyPeerWrites (storeAdvanced p c.base i t a value) writes := by
  unfold storeAdvanced
  rw [prepare_peers,patchWord_commute_peers]
  · exact put_peers _ .PC _ _
  intro w present j hj clash
  have equal := (b.contiguous a authorized j hj).trans clash.symm
  rcases b.writeSpan authorized with stack | state
  · exact (safe w present).2 c.stack (by simp [Call.loans]) _ (stack j hj) equal
  · exact (safe w present).2 c.state (by simp [Call.loans]) _ (state j hj) equal

theorem Boundary.peerReady {c : Call} {p : Mapping} {s t : Machine} (b : Boundary c p s)
    (st : Stable p s t) (loaded : Loaded c p t) (i : Fin 17)
    (atPC : t.regs.get? .PC = some (sitePC c.base i))
    (writes : List PeerWrite) (safe : ∀ w ∈ writes, PeerSafe c p w.1) :
    Stable p s (applyPeerWrites t writes) ∧ Loaded c p (applyPeerWrites t writes) ∧
      FetchContext (p.view (applyPeerWrites t writes)) (applyPeerWrites t writes) c.base i := by
  have stable := st.trans (Stable.peers t writes (fun w present => (safe w present).1))
  have image := loaded.peers b writes safe
  exact ⟨stable, image, b.ready stable image i (by simpa only [applyPeerWrites_regs] using atPC)⟩

theorem Boundary.store {c : Call} {p : Mapping} {s t : Machine} (e : Boundary c p s)
    (stable : Stable p s t) (loaded : Loaded c p t) (i : Fin 17) (pc : t.regs.get? .PC = some (sitePC c.base i))
    (src base : regidx) (imm : BitVec 12) (word ptr addr : Address)
    (instruction : (siteAt i).scalar = .STORE (imm, src, base, 8))
    (known : (rX_bits src).run (prepare c.base i t) = .ok word (prepare c.base i t))
    (pointer : (rX_bits base).run (prepare c.base i t) = .ok ptr (prepare c.base i t))
    (effective : ptr + imm.signExtend 64 = addr)
    (authorized : c.writable p s addr) (aligned : addr.toNat % 8 = 0) :
    let next := storeAdvanced p c.base i t addr word
    fetchedStep c.base i t next ∧ Stable p s next ∧ Loaded c p next := by
  have prep := stable.put .nextPC (sequential c.base i) rfl
  have ram := e.write (prepare c.base i t) prep addr authorized
  let target := patchWord (prepare c.base i t) (p.physical addr) word
  have effect : (Handle.RISCV64.executeScalar (siteAt i).scalar).run (prepare c.base i t) =
      .ok (.Retire_Success ()) target := by
    rw [instruction]
    exact scalar_store _ _ word src base imm known
      (vmem_store ram aligned base _ pointer effective)
  have nextPC : target.regs.get? .nextPC = some (sequential c.base i) := read_put _ _ _
  refine ⟨(e.ready stable loaded i pc).retire effect _ nextPC,
    (prep.patch _ _ (e.ordinary addr authorized)).put .PC _ rfl, ?_⟩
  exact (e.patchLoaded (loaded.memory (s := t) (t := prepare c.base i t) rfl) authorized word).memory rfl

theorem Boundary.load {c : Call} {p : Mapping} {s t : Machine} (e : Boundary c p s)
    (stable : Stable p s t) (loaded : Loaded c p t) (i : Fin 17) (pc : t.regs.get? .PC = some (sitePC c.base i))
    (src dst : regidx) (reg : Register) (castWord : Address → RegisterType reg) (imm : BitVec 12) (pointer address : Address)
    (instruction : (siteAt i).scalar = .LOAD (imm, src, dst, false, 8))
    (known : (rX_bits src).run (prepare c.base i t) = .ok pointer (prepare c.base i t))
    (allowed : c.readable address) (effective : pointer + imm.signExtend 64 = address)
    (aligned : address.toNat % 8 = 0)
    (write : ∀ value, (wX_bits dst value).run (prepare c.base i t) = .ok () (put (prepare c.base i t) reg (castWord value)))
    (notNext : .nextPC ≠ reg) :
    let word := mappedBytes (p.view t) address 8
    fetchedStep c.base i t (advanceRegister c.base i t reg (castWord word)) := by
  have prep := stable.put .nextPC (sequential c.base i) rfl
  obtain ⟨status, mode, atStatus, mp, user, modeRun⟩ := e.dataProfile _ prep
  have ram := (e.read _ prep address allowed).ordinary
  have unmasked := e.readUnmasked _ prep address allowed
  have read := WakeAt.RISCV64.input_vmem_from_RAM status mode atStatus mp user modeRun
    ram aligned src known effective unmasked
  exact (e.ready stable loaded i pc).load_word src dst imm _ instruction read (write _) (by
    rw [read_put_other _ _ _ _ notNext]
    exact read_put _ _ _)

theorem Boundary.closeRegister {c : Call} {p : Mapping} {s t : Machine} (b : Boundary c p s)
    (st : Stable p s t) (loaded : Loaded c p t) (i : Fin 17)
    (atPC : t.regs.get? .PC = some (sitePC c.base i)) (reg : Register) (value : RegisterType reg)
    (observes : observed c.base i t = wrapperEvent c p s i)
    (handler : ∀ u, u.regs = t.regs → ∀ mapping,
      FetchContext mapping u c.base i → fetchedStep c.base i u (advanceRegister c.base i u reg value)) :
    ClosedStep c p s i t (advanceRegister c.base i t reg value) := by
  refine ⟨observes, ?_⟩
  intro writes safe
  rw [← advance_peers]
  exact handler _ (applyPeerWrites_regs _ _) _ (b.peerReady st loaded i atPC writes safe).2.2

theorem Boundary.closeStore {c : Call} {p : Mapping} {s t : Machine} (b : Boundary c p s)
    (st : Stable p s t) (loaded : Loaded c p t) (i : Fin 17)
    (atPC : t.regs.get? .PC = some (sitePC c.base i))
    (src base : regidx) (imm : BitVec 12) (word ptr addr : Address) (authorized : c.writable p s addr)
    (instruction : (siteAt i).scalar = .STORE (imm, src, base, 8))
    (carrier : ∀ m, m.regs = (prepare c.base i t).regs → (rX_bits src).run m = .ok word m)
    (pointer : ∀ m, m.regs = (prepare c.base i t).regs → (rX_bits base).run m = .ok ptr m)
    (effective : ptr + imm.signExtend 64 = addr)
    (aligned : addr.toNat % 8 = 0) (observes : observed c.base i t = wrapperEvent c p s i) :
    ClosedStep c p s i t (storeAdvanced p c.base i t addr word) := by
  refine ⟨observes, ?_⟩
  intro writes safe
  obtain ⟨stable, image, ready⟩ := b.peerReady st loaded i atPC writes safe
  rw [← store_peers b t i addr word authorized writes safe]
  exact (b.store stable image i ready.pc src base imm word ptr addr instruction
    (carrier _ (by rw [prepare_peers, applyPeerWrites_regs]))
    (pointer _ (by rw [prepare_peers, applyPeerWrites_regs])) effective authorized aligned).1

theorem Boundary.closeLoad {c : Call} {p : Mapping} {s t : Machine} (b : Boundary c p s)
    (st : Stable p s t) (loaded : Loaded c p t) (i : Fin 17)
    (atPC : t.regs.get? .PC = some (sitePC c.base i))
    (src dst : regidx) (reg : Register) (castWord : Address → RegisterType reg)
    (imm : BitVec 12) (pointer address value : Address)
    (instruction : (siteAt i).scalar = .LOAD (imm, src, dst, false, 8))
    (carrier : ∀ m, m.regs = (prepare c.base i t).regs → (rX_bits src).run m = .ok pointer m)
    (allowed : c.readable address) (effective : pointer + imm.signExtend 64 = address)
    (aligned : address.toNat % 8 = 0) (word : mappedBytes (p.view t) address 8 = value)
    (write : ∀ m value, (wX_bits dst value).run m = .ok () (put m reg (castWord value)))
    (notNext : .nextPC ≠ reg) (observes : observed c.base i t = wrapperEvent c p s i) :
    ClosedStep c p s i t (advanceRegister c.base i t reg (castWord value)) := by
  refine ⟨observes, ?_⟩
  intro writes safe
  obtain ⟨stable, image, ready⟩ := b.peerReady st loaded i atPC writes safe
  obtain ⟨region, member, span⟩ := b.readSpan allowed
  have preserved := (mappedBytes_peers p t address 8 writes (fun w hw j hj =>
    (safe w hw).2 region member _ (span j hj))).trans word
  have ran := b.load stable image i ready.pc src dst reg castWord imm pointer address instruction
    (carrier _ (by rw [prepare_peers, applyPeerWrites_regs])) allowed effective aligned (write _) notNext
  dsimp only at ran
  rw [preserved] at ran
  rw [← advance_peers]
  exact ran

end Libp2p.OnAppScore.RISCV64
