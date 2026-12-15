import Proofs.PromiseKeepRISCV64Ops

import Proofs.QEventRISCV64Support
import Proofs.PromiseKeepReference

namespace Libp2p.PromiseKeep.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Libp2p.VarintLength.RISCV64 (patchWord patchByte patchWord_mem_congr execute_return applyPeerWrites patchWord_commute_peers)
open Libp2p.ShellPollSet.RISCV64 (patchWord_outside)

def stored (i : Fin 26) (base physical word : Address) (t : Machine) : Machine :=
  put (patchWord (prepared base i t) physical word) .PC (sequentialTarget base i)

theorem ordinary_count {p : Placement} {s : Machine} {base state query stop : Address}
    {q : Request} (entry : Boundary p s base state query stop q) {row : Address} (inside : InTable query row) {d : Nat}
    (aligned : d % 8 = 0) (fit : d ≤ 48) (i : Nat) (hi : i < 8) :
    p.ordinary (p.physical (row + BitVec.ofNat 64 d) + BitVec.ofNat 64 i) := by
  rw [← entry.contiguous row inside d aligned fit i hi]
  exact entry.ordinaryOutput _ (fits inside fit hi)

theorem code_count {p : Placement} {s : Machine} {base state query stop : Address}
    {q : Request} (entry : Boundary p s base state query stop q) {row : Address} (inside : InTable query row) {d : Nat}
    (aligned : d % 8 = 0) (fit : d ≤ 48) (i : Nat) (hi : i < executableExtent) :
    ∀ j < 8, p.physical (base + BitVec.ofNat 64 i) ≠ p.physical (row + BitVec.ofNat 64 d) + BitVec.ofNat 64 j := by
  intro j hj
  rw [← entry.contiguous row inside d aligned fit j hj]
  exact entry.outputCodeApart _ (fits inside fit hj) i hi

theorem stable_patch {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request}
    (entry : Boundary p s base state query stop q) {row : Address} (inside : InTable query row) {d : Nat}
    (aligned : d % 8 = 0) (fit : d ≤ 48)
    (stable : Stable p s t) (word : Address) :
    Stable p s (patchWord t (p.physical (row + BitVec.ofNat 64 d)) word) := by
  unfold patchWord
  generalize indicesEq : List.range 8 = indices
  have valid : ∀ i ∈ indices, i < 8 := by rw [← indicesEq]; simp
  clear indicesEq
  induction indices generalizing t with
  | nil => exact stable
  | cons i rest ih =>
    apply ih
    · have inOutput := ordinary_count entry inside aligned fit i (valid i (by simp))
      exact ⟨stable.registers, stable.tags, stable.effects, stable.cycles, stable.choices,
        stable.memory.trans (RAMFrame.insert inOutput _)⟩
    · intro j member
      exact valid j (by simp [member])

theorem patched_image {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (entry : Boundary p s base state query stop q) {row : Address} (inside : InTable query row) {d : Nat}
    (aligned : d % 8 = 0) (fit : d ≤ 48)
      (loaded : ImageMapped (p.view t) base) (word : Address) :
    ImageMapped (p.view (patchWord t (p.physical (row + BitVec.ofNat 64 d)) word)) base := by
  intro i bound
  change ((patchWord t (p.physical (row + BitVec.ofNat 64 d)) word).mem[(p.physical (base + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  have size : Libp2p.PromiseKeep.RISCV64.image.length ≤ executableExtent := by decide +kernel
  rw [patchWord_outside _ _ _ _ (code_count entry inside aligned fit i (by omega))]
  exact loaded i bound

theorem patch_regs (s : Machine) (physical v : Address) :
    (patchWord s physical v).regs = s.regs := by rfl

theorem store_prefix {p : Placement} {s t : Machine} {base state query stop word ptr : Address}
    {q : Request} (entry : Boundary p s base state query stop q) {row : Address} (inside : InTable query row) {d : Nat}
    (aligned : d % 8 = 0) (fit : d ≤ 48)
    (i : Fin 26) (live : Live p s base t i)
    (src dst : regidx) (disp : BitVec 12)
    (shape : (siteAt i).scalar = .STORE (disp,src,dst,8))
    (effective : ptr + sign_extend (m := 64) disp = row + BitVec.ofNat 64 d)
    (pointer : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits dst).run u = .ok ptr u)
    (known : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits src).run u = .ok word u) :
    Prefix p base stop state query q t [siteObservation base i t] (stored i base (p.physical (row + BitVec.ofNat 64 d)) word t) := by
  have target : (patchWord (prepared base i t) (p.physical (row + BitVec.ofNat 64 d)) word).regs.get? .nextPC =
      some (sequentialTarget base i) := by
    rw [patch_regs]
    exact read_put _ _ _
  apply instruction_prefix entry live.stable live.image i live.pc ?_ target
  intro writes safe
  let u := prepared base i (applyPeerWrites t writes)
  have stableU : Stable p s u := ((local_context live.stable live.image writes safe).1).put .nextPC _ rfl
  have regs := prepared_regs_peers base i t writes
  have grant := QEvent.RISCV64.output_vmem (value := word) disp effective
    (entry.write row inside d aligned fit u stableU) (entry.wordAligned row inside d aligned fit) (pointer u regs)
  have effect := QEvent.RISCV64.execute_store_value u _ word src dst disp (known u regs) grant
  have apart : ∀ w ∈ writes, ∀ k < 8, w.1 ≠ p.physical (row + BitVec.ofNat 64 d) + BitVec.ofNat 64 k :=
    fun w h k hk => by
      rw [← entry.contiguous row inside d aligned fit k hk]
      exact (safe w h).2.2.2.1 _ (fits inside fit hk)
  rw [shape]
  simpa only [u, prepared, put_peers, patchWord_commute_peers _ _ _ writes apart] using effect

theorem Live.stored_next {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} {i j : Fin 26} (live : Live p s base t i)
    (entry : Boundary p s base state query stop q) {row : Address} (inside : InTable query row) {d : Nat}
    (aligned : d % 8 = 0) (fit : d ≤ 48)
    (v : Address) (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    Live p s base (stored i base (p.physical (row + BitVec.ofNat 64 d)) v t) j := by
  have ready : Stable p s (prepared base i t) := live.stable.put .nextPC _ rfl
  have code : ImageMapped (p.view (prepared base i t)) base := live.image
  refine ⟨(stable_patch entry inside aligned fit ready v).put .PC _ rfl, ?_, ?_⟩
  · exact patched_image entry inside aligned fit code v
  · rw [stored, read_put, sequentialTarget, sitePC, sitePC, BitVec.add_assoc, ← BitVec.ofNat_add, next]

theorem return_prefix {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (entry : Boundary p s base state query stop q)
    (i : Fin 26) (shape : (siteAt i).scalar = .JALR (0, .Regidx 1, .Regidx 0))
    (stable : Stable p s t) (image : ImageMapped (p.view t) base)
    (pc : t.regs.get? .PC = some (sitePC base i)) :
    Prefix p base stop state query q t [siteObservation base i t] (jumpAdvanced base i t stop) := by
  apply instruction_prefix entry stable image i pc ?_ (read_put _ _ _)
  intro writes safe
  let u := prepared base i (applyPeerWrites t writes)
  have ready : Stable p s u := ((local_context stable image writes safe).1).put .nextPC _ rfl
  have link : u.regs.get? .x1 = some stop := (ready.registers .x1 rfl).trans entry.returnPointer
  obtain ⟨compressed, landing⟩ := entry.profile u ready
  have effect := execute_return u stop (sequentialTarget base i) link (read_put _ _ _)
    entry.returnEven ⟨compressed, landing⟩
  rw [shape]
  simpa only [u, prepared, put_peers] using effect


end Libp2p.PromiseKeep.RISCV64
