import Proofs.IdxFindRISCV64Ops
import Proofs.ConnHandleRISCV64Registers
import Proofs.OnStreamResetRISCV64Boundary
import Proofs.StreamResetRISCV64Memory
import Proofs.ShellPollSetRISCV64Boundary

noncomputable section
namespace Libp2p.OnStreamReset.RISCV64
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




theorem childLocal {a : Address} (h : c.child.localMem.Contains a) :
    c.localMem.Contains a := by
  change (c.frame-32).toNat ≤ a.toNat ∧ a.toNat < (c.frame-32).toNat + 32 at h
  change (c.frame-32).toNat ≤ a.toNat ∧ a.toNat < (c.frame-32).toNat + 48
  omega

theorem frameByte (e : Boundary c p s) {i : Nat} (h : i < 16) :
    c.localMem.Contains (address c.frame i) := by
  have space := e.space
  change (c.frame-32).toNat ≤ (address c.frame i).toNat ∧
    (address c.frame i).toNat < (c.frame-32).toNat + 48
  unfold address word StreamReset.word HeapFree.word Call.frame
  bv_omega

theorem slotByte (e : Boundary c p s) {i : Nat} (h : i < 8) :
    c.localMem.Contains (address c.slot i) := by
  change c.localMem.Contains (address (address c.frame 8) i)
  unfold address word StreamReset.word HeapFree.word
  rw [address_offset]
  exact frameByte e (show 8 + i < 16 by omega)

theorem wordOwned (e : Boundary c p s) {a : Address} (ok : c.writable a) :
    ∀ j < 8, c.owned (address a j) := by
  intro j hj
  rcases ok with rfl|rfl|ok
  · exact .inr (frameByte e (by omega))
  · exact .inr (slotByte e hj)
  rcases ok with rfl|rfl|rfl|rfl|⟨i,si,rfl⟩
  · exact .inr (region_contains_offset _ e.frameValid j (show j < 48 by omega))
  · right
    change c.localMem.Contains (address (address c.child.frame 16) j)
    unfold address word StreamReset.word HeapFree.word
    rw [address_offset]
    exact region_contains_offset _ e.frameValid _ (show 16+j < 48 by omega)
  · right
    change c.localMem.Contains (address (address c.child.frame 8) j)
    unfold address word StreamReset.word HeapFree.word
    rw [address_offset]
    exact region_contains_offset _ e.frameValid _ (show 8+j < 48 by omega)
  · right
    change c.localMem.Contains (address (address c.child.frame 24) j)
    unfold address word StreamReset.word HeapFree.word
    rw [address_offset]
    exact region_contains_offset _ e.frameValid _ (show 24+j < 48 by omega)
  left
  change c.heap.Contains (address (address c.state i) j)
  unfold address word StreamReset.word HeapFree.word
  rw [address_offset]
  exact region_contains_offset _ e.heapValid _ (show i+j < c.q.reset.heap.extent from by
    have lim : i+8 ≤ c.q.reset.heap.extent := si.2
    omega)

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

end Libp2p.OnStreamReset.RISCV64
