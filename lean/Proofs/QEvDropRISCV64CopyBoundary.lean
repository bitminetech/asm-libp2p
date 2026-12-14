import Proofs.CopyRISCV64TraceBounds
import Proofs.CopyRISCV64Schedule
import Proofs.QEvDropRISCV64Ready

noncomputable section

namespace Libp2p.QEvDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open QEvent.RISCV64 (Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (region_contains_offset patchWord applyPeerWrites)
open MplexHeader.RISCV64 (physicalApart)

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Placement} {s t u : Machine} {i j : Fin 33}

theorem Stable.afterCopy (start : Stable p s t) (rest : Copy.RISCV64.Stable p t u) : Stable p s u := by
  apply start.trans
  refine ⟨?_, rest.1.tags, rest.1.effects, rest.1.cycles, rest.1.choices, rest.2⟩
  intro r keep
  exact rest.1.registers r (by cases r <;> first | rfl | contradiction)

theorem readJob (h : Ready c p s t) : Copy.RISCV64.readCopyJob p t (c.slot 0) = wordJob c := by
  unfold Copy.RISCV64.readCopyJob Copy.RISCV64.descriptorWord wordJob
  rw [show c.slot 0 = c.frameBase by simp [Call.slot]]
  have plain (b : BitVec 64) : extend_value false b = b := by
    unfold extend_value sign_extend Sail.BitVec.signExtend
    bv_decide
  simp only [plain]
  congr 1
  · exact h.saved.words 0 (by decide)
  · exact h.saved.words 1 (by decide)
  · exact h.saved.words 2 (by decide)
  · exact h.saved.words 3 (by decide)
  · exact h.saved.words 4 (by decide)
  · exact h.saved.words 5 (by decide)

theorem serialized (valid : accepts c.records) :
    (wordJob c).toJob = copyJob c.records c.accepted := by
  have bound := valid.1
  have total := count_conservation c.records c.accepted
  have fitsOrigin : partOffset + removed c.records c.accepted < 2^64 := by
    unfold partOffset capacity at *
    omega
  have fitsLength : byteCount (remaining c.records c.accepted) < 2^64 := by
    unfold capacity at bound
    omega
  unfold wordJob Copy.WordJob.toJob copyJob
  congr
  · exact Nat.mod_eq_of_lt fitsOrigin
  · exact Nat.mod_eq_of_lt fitsLength


theorem planned (valid : accepts c.records) :
    Copy.wordPlan (wordJob c) (c.slot 48) c.events = leafPlan c := by
  rw [Copy.wordPlan_exact, serialized valid, resolve_copy c.records c.accepted _ _ valid]
  simp [leafPlan, Call.queue, partOffset, BitVec.ofNat_add, BitVec.add_assoc]

def Call.copyInputs (c : Call) : List Region := [⟨c.slot 0,48⟩, ⟨c.slot 48,0⟩, c.state]

theorem wrapperInside (e : Entry c p s) (k : Fin 33) : c.text.Contains (sitePC c.base k) := by
  have bound := (site_bounds (show siteAt k ∈ sites from List.getElem_mem k.isLt)).1
  exact region_contains_offset c.text e.textValid (siteAt k).offset (by
    change (siteAt k).offset < executableExtent
    omega)

theorem copyInside (e : Entry c p s) (k : Copy.RISCV64.Index) :
    c.leafText.Contains (Copy.RISCV64.sitePC (callee c.base) k) := by
  have span := Copy.RISCV64.site_exec_footprint (base := callee c.base) e.leafValid k
  simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using span 0 (by decide)

theorem outsideResume (e : Entry c p s) (k : Copy.RISCV64.Index) :
    Copy.RISCV64.sitePC (callee c.base) k ≠ resume c.base := by
  intro eq
  exact e.textApart (resume c.base) (wrapperInside e 30) (eq ▸ copyInside e k)

end Libp2p.QEvDrop.RISCV64
