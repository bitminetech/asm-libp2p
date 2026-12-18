import Proofs.ShellAcceptPendingRISCV64Clear
import Proofs.ShellAcceptPendingRISCV64Prepare
namespace Libp2p.ShellAcceptPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

open ShellAddress.RISCV64 (value)
variable {q : Request}

def Retained (p : Placement) (state : Args) (t u : Machine) :=
  ∀ j, j < 132 → u.mem[(p.physical (source state+word j)).toNat]? =
    t.mem[(p.physical (source state+word j)).toNat]?

theorem Retained.congr (h : Retained p state t u) (eq : v.mem = u.mem) :
    Retained p state t v := fun i hi => by rw [eq];exact h i hi

theorem Retained.valueEq (h : Retained p state t u) :
    value p u (source state) (lengthPtr state) = value p t (source state) (lengthPtr state) := by
  have read (i n : Nat) (lim : i+n ≤ 132) :
      mappedBytes (p.view u) (source state+word i) n =
      mappedBytes (p.view t) (source state+word i) n := by
    apply MplexHeader.RISCV64.mapped_equal
    intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact congrArg (fun w : Option (BitVec 8) => w.getD 0) (h (i+j) (by omega))
  have len : lengthPtr state = source state+word 128 := by
    simp [lengthPtr,source,word,BitVec.add_assoc]
  have fam := read 0 2 (by decide)
  simp only [show word 0 = 0#64 from rfl,BitVec.add_zero] at fam
  unfold value
  rw [len,read 128 4 (by decide),fam]
  simp only [show (2 : Address) = word 2 from rfl,show (4 : Address) = word 4 from rfl,
      show (8 : Address) = word 8 from rfl,show (16 : Address) = word 16 from rfl,
      read 2 2 (by decide),read 4 4 (by decide),read 8 8 (by decide),read 16 8 (by decide)]

theorem optionRetains (b : Boundary p s base state stop) (t : Machine) :
    Retained p state t (store p t (state.frame+200) 1) := by
  intro j hj
  apply ShellLayout.RISCV64.patchWord_outside
  intro k hk eq
  change p.physical (source state+word j) = p.physical (state.frame+word 200)+word k at eq
  rw [← b.contiguous _ (scratch b 200 (by decide) (by decide)) k hk] at eq
  have same := b.stackDistinct (64+j) (by omega) (200+k) (by omega)
    (by simpa [source,word,BitVec.ofNat_add,BitVec.add_assoc] using eq)
  omega

theorem retainEvent (b : Boundary p s base state stop) (h : Retained p state t u)
    (space : 56 ≤ state.request.room) (i : Nat) (fit : i+8 ≤ 56) (align : i%8 = 0) :
    Retained p state t (store p u (dest state state.request+word i) 0) := by
  intro j hj
  refine Eq.trans (ShellLayout.RISCV64.patchWord_outside u _ _ _ ?_) (h j hj)
  intro k hk eq
  have sl := recordSlot b b.valid rfl space i fit align
  unfold dest at eq
  rw [← b.contiguous _ sl k hk] at eq
  unfold Request.room at space
  have occupied := b.eventSeparate (p.physical (source state+word j))
    ⟨state.request.cursor+(i+k),by omega,
      by simpa only [word,BitVec.ofNat_add,BitVec.add_assoc] using eq⟩
  exact occupied.2 ⟨64+j,by omega,by simp [source,word,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem Held.writeRecord (b : Boundary p s base state stop) (h : Held p s state stop q t)
    (space : 56 ≤ q.room) (i : Nat) (fit : i+8 ≤ 56) (align : i%8 = 0) (val : Word) :
    Held p s state stop q (store p t (dest state q+word i) val) := by
  apply Held.after b h
  intro x free
  apply ShellLayout.RISCV64.patchWord_outside
  intro j hj eq
  have sl : Slot state (dest state q+word i) := recordSlot b h.valid h.extent space i fit align
  rw [eq,← b.contiguous _ sl j hj] at free
  apply free
  simpa only [word,BitVec.ofNat_add,BitVec.add_assoc] using
    (Private.eventByte (p := p) h.valid h.extent space (i+j) (by omega))

end Libp2p.ShellAcceptPending.RISCV64
