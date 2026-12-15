import Proofs.IdxFindRISCV64Ops
import Proofs.ConnHandleRISCV64Registers
import Proofs.ConnOutRISCV64Boundary
import Proofs.ConnOutFrame
import Proofs.ConnOutRISCV64Stage
import Proofs.ShellPollSetRISCV64Boundary

noncomputable section
namespace Libp2p.ConnOut.RISCV64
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


open SeenFind (AtByte subrange)

theorem frameAt (e : Boundary c p s) (k : Nat) (hk : k < 176) :
    c.wholeFrame.Contains (address c.frameBase k) :=
  region_contains_offset _ e.frameValid k hk

theorem frameWord (e : Boundary c p s) (k : Nat) (hk : k+8 ≤ 176) :
    Span c.wholeFrame (address c.frameBase k) 8 := by
  intro j hj
  rw [address,address_offset]
  exact frameAt e (k+j) (by omega)

theorem connWord (e : Boundary c p s) (k : Nat) (hk : k+8 ≤ 1680) :
    Span c.state (address c.conn k) 8 := by
  intro j hj
  rw [address,address_offset]
  exact region_contains_offset _ e.connValid (k+j) (by change k+j < 1680;omega)

theorem wordOwned (e : Boundary c p s) {a : Address} (ok : c.writable a) :
    ∀ j < 8, c.owned (address a j) := by
  intro j hj
  rcases ok with rfl|rfl|rfl|h
  · exact .inl (frameAt e j (by omega))
  · exact .inl (frameWord e 16 (by decide) _ hj)
  · exact .inl (frameWord e 32 (by decide) _ hj)
  rcases h with rfl|rfl|rfl
  · exact .inr (connWord e 152 (by decide) _ hj)
  · exact .inr (connWord e 1624 (by decide) _ hj)
  · exact .inl (frameWord e 24 (by decide) _ hj)

theorem ordinaryWord (e : Boundary c p s) {a : Address} (ok : c.writable a) :
    ∀ j < 8, p.ordinary (p.physical a + BitVec.ofNat 64 j) := by
  intro j hj
  exact (congrArg p.ordinary (e.contiguous a ok j hj)).mp (e.ordinary _ (wordOwned e ok j hj))

theorem stageInside (e : Boundary c p s) {a : Address} (h : AtByte c.buf 144 a) :
    c.wholeFrame.Contains a := by
  obtain ⟨j,rfl⟩ := h
  unfold Call.buf
  change c.wholeFrame.Contains (address (address c.frameBase 32) j.val)
  rw [addr_add];exact frameAt e _ (by omega)

theorem stageDistinct (e : Boundary c p s) : ∀ i < 144, ∀ j < 144,
    p.physical (address c.buf i) = p.physical (address c.buf j) → i = j := by
  intro i hi j hj eq
  exact (addr_inj (p := c.buf) (i := i) (j := j) (by omega) (by omega)).mp
    (e.injective _ _ (.inl (stageInside e (atAddr _ hi))) (.inl (stageInside e (atAddr _ hj))) eq)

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

end Libp2p.ConnOut.RISCV64
