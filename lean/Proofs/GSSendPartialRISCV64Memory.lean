import Proofs.IdxFindRISCV64Ops
import Proofs.ConnHandleRISCV64Registers
import Proofs.GSSendPartialRISCV64Boundary
import Proofs.GSSendPartialWords
import Proofs.ShellPollSetRISCV64Boundary

noncomputable section
namespace Libp2p.GSSendPartial.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem wordOwned (e : Boundary c p s) {a : Address} (ok : c.writable a) :
    ∀ j < 8, c.owned (address a j) := by
  intro j hj
  have part (r : Region) (v : r.Valid) (i : Nat) (cap : i+8 ≤ r.size) :
      r.Contains (address (r.base+word i) j) := by
    unfold address word GSRpc.word GSAlloc.word
    rw [address_offset]
    exact region_contains_offset _ v _ (by omega)
  rcases ok with (rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl)|⟨i,si,rfl⟩
  · exact .inr (.inl (region_contains_offset _ e.frameValid j (show j < 32 by omega)))
  · exact .inr (.inl (part _ e.frameValid 8 (by simp [Call.localMem])))
  · exact .inr (.inl (part _ e.frameValid 16 (by simp [Call.localMem])))
  · exact .inr (.inl (part _ e.frameValid 24 (by simp [Call.localMem])))
  · exact .inr (.inr (region_contains_offset _ e.argValid j (show j < 152 by omega)))
  · exact .inr (.inr (part _ e.argValid 8 (by simp [Call.arg])))
  · exact .inr (.inr (part _ e.argValid 16 (by simp [Call.arg])))
  · exact .inr (.inr (part _ e.argValid 24 (by simp [Call.arg])))
  left
  change c.heap.Contains (address (address c.state i) j)
  unfold address word GSRpc.word GSAlloc.word
  rw [address_offset]
  exact region_contains_offset _ e.heapValid _ (show i+j < c.q.heap.extent from by have := si.2; omega)

theorem ordinaryWord (e : Boundary c p s) {a : Address} (ok : c.writable a) :
    ∀ j < 8, p.ordinary (p.physical a + BitVec.ofNat 64 j) := by
  intro j hj
  exact (congrArg p.ordinary (e.contiguous a ok j hj)).mp (e.ordinary _ (wordOwned e ok j hj))

def SameOn (p : Mapping) (s t : Machine) (r : Region) : Prop :=
  ∀ a, r.Contains a → (p.view t).byteAt a = (p.view s).byteAt a

theorem patchAway (e : Boundary c p s) {a : Address} (ok : c.writable a)
    (v : Address) (r : Region) (d : ∀ x, r.Contains x → c.protected x) :
    SameOn p t (patchWord t (p.physical a) v) r := by
  intro x hx
  change ((patchWord t (p.physical a) v).mem[(p.physical x).toNat]?).getD 0 =
      (t.mem[(p.physical x).toNat]?).getD 0
  rw [ShellPollSet.RISCV64.patchWord_outside]
  intro j hj eq
  exact e.apart _ (wordOwned e ok j hj) _ (d _ hx) (eq.trans (e.contiguous a ok j hj).symm)

end Libp2p.GSSendPartial.RISCV64
