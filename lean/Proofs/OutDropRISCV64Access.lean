import Proofs.OutDropRISCV64Locality
import Proofs.CopyRISCV64Equal
import Proofs.CopyRISCV64Schedule
import Proofs.QEventRISCV64Support
import Proofs.QEventRISCV64Interleavings

noncomputable section

namespace Libp2p.OutDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites patchWord mappedBytes_peers patchWord_commute_peers
  region_contains_offset view_patch_peer patchByte)
open WakeAt.RISCV64 (input_vmem_from_RAM)

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open ShellPollSet.RISCV64 (patchWord_outside)
open VarintLength.RISCV64 (patchWord_mem_congr)

theorem Entry.writableSpan {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) {a : Address}
    (allowed : c.writable a) : Span c.frame a 8 ∨ Span c.buffer a 8 := by
  rcases allowed with rfl | ⟨k,rfl⟩
  · exact .inr (spanHeader e.bufferValid)
  · exact .inl (slotSpan e.frameValid k)

theorem Entry.writeOrdinary {c : Call} {p : Placement} {s : Machine} (e : Entry c p s)
    (a : Address) (allowed : c.writable a) :
    ∀ i < 8, p.ordinary (p.physical a + BitVec.ofNat 64 i) := by
  intro i hi
  rw [← e.contiguous a (.inl allowed) i hi]
  exact e.ordinary _ ((e.writableSpan allowed).imp (fun h => h i hi) (fun h => h i hi))

def storeAdvanced (p : Placement) (base : Address) (i : Fin 30) (s : Machine)
    (address word : Address) : Machine :=
  put (patchWord (prepare base i s) (p.physical address) word) .PC (sequential base i)

theorem Entry.patchLoaded {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s)
    (loaded : Loaded c p t) {a : Address} (target : c.writable a) (value : Address) :
    Loaded c p (patchWord t (p.physical a) value) := by
  have unchanged (text : Region) (avoid : ∀ j < 8, ∀ x, text.Contains x →
      p.physical (a + BitVec.ofNat 64 j) ≠ p.physical x) (x : Address)
      (isText : text.Contains x) :
      (p.view (patchWord t (p.physical a) value)).byteAt x = (p.view t).byteAt x := by
    change ((patchWord t (p.physical a) value).mem[(p.physical x).toNat]?).getD 0 =
      (t.mem[(p.physical x).toNat]?).getD 0
    rw [patchWord_outside]
    intro j hj eq
    exact avoid j hj x isText ((e.contiguous a (.inl target) j hj).trans eq.symm)
  have sep := e.writableSpan target
  constructor
  · intro i hi
    rw [unchanged c.text (fun j hj x atText => sep.elim
      (fun frame => e.frameProtected c.text (by simp) _ (frame j hj) x atText)
      (fun state => e.bufferProtected c.text (by simp) _ (state j hj) x atText)) (c.base + BitVec.ofNat 64 i)
      (region_contains_offset _ e.textValid i (by
        have h : image.length ≤ executableExtent := by decide +kernel
        exact Nat.lt_of_lt_of_le hi h))]
    exact loaded.wrapper i hi
  · intro i hi
    rw [unchanged c.copyText (fun j hj x atText => sep.elim
      (fun frame => e.frameProtected c.copyText (by simp) _ (frame j hj) x atText)
      (fun state => e.bufferProtected c.copyText (by simp) _ (state j hj) x atText)) (callee c.base + BitVec.ofNat 64 i)
      (region_contains_offset _ e.copyValid i (by
        have h : Copy.RISCV64.image.length ≤ Copy.RISCV64.executableExtent := by decide +kernel
        change i < Copy.RISCV64.executableExtent
        omega))]
    exact loaded.leaf i hi

theorem stored_reg {p : Placement} {base : Address} {i : Fin 30} {s : Machine} {r : Register}
    (a v : Address) (noPC : r ≠ .PC) (noNext : r ≠ .nextPC) :
    (storeAdvanced p base i s a v).regs.get? r = s.regs.get? r :=
  (read_put_other _ _ _ _ noPC).trans (prepare_read noNext)

theorem stored_mem {p : Placement} {base : Address} {i : Fin 30} {s : Machine} (a v : Address) :
    (storeAdvanced p base i s a v).mem = (patchWord s (p.physical a) v).mem :=
  patchWord_mem_congr _ _ _ _ rfl

theorem AtSite.store {c : Call} {p : Placement} {before s : Machine} {i j : Fin 30}
    (entry : Entry c p before) (here : AtSite c p before s i) (a v : Address)
    (allowed : c.writable a)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    AtSite c p before (storeAdvanced p c.base i s a v) j :=
  ⟨(((here.stable.put .nextPC _ rfl).patch _ _ (entry.writeOrdinary _ allowed)).put .PC _ rfl),
    (entry.patchLoaded here.loaded allowed v).memory (stored_mem a v),
    (read_put _ _ _).trans (congrArg some (nextPC _ _ _ adjacent))⟩

theorem ClosedStep.load {c : Call} {p : Placement} {s t : Machine}
    (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t) (i : Fin 30)
    (pc : t.regs.get? .PC = some (sitePC c.base i)) (reg : Register) (value : Address)
    (toReg : Address → RegisterType reg) (noNext : .nextPC ≠ reg)
    (src dst : regidx) (disp : BitVec 12) (shape : (siteAt i).scalar = .LOAD (disp, src, dst, false, 8))
    (pointer address : Address) (effective : pointer + disp.signExtend 64 = address)
    (allowed : c.readable address) (aligned : address.toNat % 8 = 0)
    (data : mappedBytes (p.view t) address 8 = value)
    (loan : ∃ r ∈ c.regions, Span r address 8)
    (readReg : ∀ m : Machine, m.regs = (prepare c.base i t).regs → (rX_bits src).run m = .ok pointer m)
    (writeReg : ∀ m : Machine, (wX_bits dst value).run m = .ok () (put m reg (toReg value)))
    (obs : observed c i t = wrapperEvent c i) :
    ClosedStep c p i t (advanceRegister c.base i t reg (toReg value)) := by
  refine ⟨wrapper_live e i pc, obs, ?_⟩
  intro writes safe
  let u := applyPeerWrites t writes
  let m := prepare c.base i u
  have stable' := stable.trans (Stable.peers t writes (fun w mem => (safe w mem).1))
  have stableM := stable'.put .nextPC (sequential c.base i) rfl
  have loaded' := loaded.peers e writes safe
  have pc' : u.regs.get? .PC = some (sitePC c.base i) := by simpa only [u, applyPeerWrites_regs] using pc
  have physical := (e.read m stableM address 8 (.inr rfl) (.inl ⟨rfl, allowed⟩) (fun _ => aligned)).ordinary
  obtain ⟨⟨status, atStatus, mp⟩, user, ⟨mode, trans⟩⟩ := e.dataProfile m stableM
  have access := input_vmem_from_RAM status mode atStatus mp user trans physical aligned src
    (readReg m (preparePeers _ _ _ _)) effective (e.unmasked m stableM address 8 (.inl ⟨rfl, allowed⟩))
  obtain ⟨region, member, span⟩ := loan
  have apart : ∀ w ∈ writes, ∀ j < 8, p.physical (address + BitVec.ofNat 64 j) ≠ w.1 :=
    fun w inside j hj => ((safe w inside).2 region member _ (span j hj)).symm
  have cell : mappedBytes (p.view m) address 8 = value := by
    change mappedBytes (p.view (applyPeerWrites t writes)) address 8 = _
    rw [mappedBytes_peers p t _ 8 writes apart]
    exact data
  rw [cell] at access
  have semantics : (QEvent.RISCV64.executeScalar (siteAt i).scalar).run m =
      .ok (.Retire_Success ()) (put m reg (toReg value)) := by
    rw [shape]
    exact Handle.RISCV64.execute_load m disp src dst value _ (writeReg m) access
  have ran := (e.ready stable' loaded' i pc').write_register reg _ noNext semantics
  simpa only [advanceRegister, prepare, u, put_peers] using ran

theorem ClosedStep.store {c : Call} {p : Placement} {s t : Machine}
    (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t) (i : Fin 30)
    (pc : t.regs.get? .PC = some (sitePC c.base i))
    (src dst : regidx) (disp : BitVec 12) (shape : (siteAt i).scalar = .STORE (disp, src, dst, 8))
    (pointer address : Address) (effective : pointer + disp.signExtend 64 = address)
    (allowed : c.writable address) (aligned : address.toNat % 8 = 0) (word : Address)
    (readDst : ∀ m : Machine, m.regs = (prepare c.base i t).regs → (rX_bits dst).run m = .ok pointer m)
    (readSrc : ∀ m : Machine, m.regs = (prepare c.base i t).regs → (rX_bits src).run m = .ok word m)
    (obs : observed c i t = wrapperEvent c i) :
    ClosedStep c p i t (storeAdvanced p c.base i t address word) := by
  refine ⟨wrapper_live e i pc, obs, ?_⟩
  intro writes safe
  let u := applyPeerWrites t writes
  let m := prepare c.base i u
  have stable' := stable.trans (Stable.peers t writes (fun w mem => (safe w mem).1))
  have stableM := stable'.put .nextPC (sequential c.base i) rfl
  have loaded' := loaded.peers e writes safe
  have pc' : u.regs.get? .PC = some (sitePC c.base i) := by simpa only [u, applyPeerWrites_regs] using pc
  have registers : m.regs = (prepare c.base i t).regs := preparePeers _ _ _ _
  have write := QEvent.RISCV64.output_vmem (value := word) disp effective (e.write m stableM address (.inl allowed) aligned)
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
    rw [← e.contiguous address (.inl allowed) j hj]
    rcases e.writableSpan allowed with frame | state
    · exact (safe z member).2 c.frame (by simp [Call.regions]) _ (frame j hj)
    · exact (safe z member).2 c.buffer (by simp [Call.regions]) _ (state j hj)
  simpa only [u, m, storeAdvanced, prepare, put_peers, patchWord_commute_peers _ _ _ writes apart] using ran

end Libp2p.OutDrop.RISCV64
