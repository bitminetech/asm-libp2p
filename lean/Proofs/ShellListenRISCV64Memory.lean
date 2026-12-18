import Proofs.MplexHeaderRISCV64Boundary
import Proofs.ShellLayoutRISCV64Equal
import Proofs.ShellListenRISCV64Control
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

open MplexHeader.RISCV64 (mapped_equal mapped_saved_word)
open ShellLayout.RISCV64 (patchWord_outside)


def Same (P : Word → Prop) (s t : Machine) :=
  ∀ x : Word, ¬P x → t.mem[x.toNat]? = s.mem[x.toNat]?

theorem Same.trans {P : Word → Prop} (h : Same P s t) (g : Same P t v) : Same P s v :=
  fun x away => (g x away).trans (h x away)
theorem Same.congr {P : Word → Prop} (h : Same P s t) (eq : v.mem = t.mem) : Same P s v :=
  fun x away => by rw [eq];exact h x away

theorem Same.read {P : Word → Prop} {a : Address} (h : Same P s t)
    (sep : ∀ x, InRange p a 8 x → ¬P x) :
    mappedBytes (p.view t) a 8 = mappedBytes (p.view s) a 8 := by
  apply mapped_equal
  intro j hj
  exact congrArg (fun x : Option (BitVec 8) => x.getD 0) (h _ (sep _ ⟨j,hj,rfl⟩))

theorem Same.write (b : Boundary p s base state stop) {a v c : Address} {n : Nat}
    (h : Same (InRange p c n) t u) (sl : Slot state a) (loc : Covers c n a) :
    Same (InRange p c n) t (store p u a v) := by
  intro x free
  refine Eq.trans (patchWord_outside u _ _ x ?_) (h x free)
  intro j hj eq
  obtain ⟨i,fit,addr⟩ := loc
  apply free
  refine ⟨i+j,by omega,?_⟩
  rw [eq,← b.contiguous _ sl j hj,addr]
  simp [word,BitVec.ofNat_add,BitVec.add_assoc]

theorem inputSlot (b : Boundary p s base state stop) : Slot state state.input :=
  ⟨b.inputAligned,.inr (.inr (.inr ⟨0,by decide,by simp [word]⟩))⟩

theorem pendingSlot (b : Boundary p s base state stop) {j : Nat} (hj : j < 4) :
    Slot state (state.slot j) := by
  have sl := dataSlot b (40+8*j) (by unfold Args.extent; omega) (by omega)
  simpa [Args.slot,word,BitVec.ofNat_add,BitVec.add_assoc] using sl

theorem entrySlot (b : Boundary p s base state stop)
    (j : Nat) (fit : j+8 ≤ 72) (align : j%8 = 0) : Slot state (state.ctx+word j) :=
  dataSlot b j fit align

theorem resultSlot (b : Boundary p s base state stop)
    (j : Nat) (fit : j+8 ≤ 40) (align : j%8 = 0) : Slot state (state.result+word j) :=
  ⟨addAlign b.resultAligned j align,.inr (.inr (.inl ⟨j,fit,rfl⟩))⟩

def Temp (p : Placement) (state : Args) := InRange p state.frame 208
def Buffer (p : Placement) (state : Args) := InRange p state.ctx state.extent

theorem stackRead (b : Boundary p s base state stop) (h : Same (Buffer p state) t u)
    (k : Nat) (fit : k+8 ≤ 208) :
    mappedBytes (p.view u) (state.frame+word k) 8 = mappedBytes (p.view t) (state.frame+word k) 8 := by
  apply Same.read h
  rintro x ⟨i,hi,eq⟩
  apply b.stackSeparate
  exact ⟨k + i, by omega, by simpa [word,BitVec.ofNat_add,BitVec.add_assoc] using eq⟩

theorem onStack (b : Boundary p s base state stop) (t : Machine) (x : Word)
    (i : Nat) (hi : i+8 ≤ 208) (align : i%8 = 0) :
    mappedBytes (p.view (store p t (state.frame+word i) x)) (state.frame+word i) 8 = x :=
  mapped_saved_word p t _ _ (b.contiguous _ (scratch b i hi align))

theorem otherStack (b : Boundary p s base state stop)
    (i j : Nat) (hi : i+8 ≤ 208) (hj : j+8 ≤ 208) (align : i%8 = 0)
    (gap : i+8 ≤ j ∨ j+8 ≤ i) (t : Machine) (x : Word) :
    mappedBytes (p.view (store p t (state.frame+word i) x)) (state.frame+word j) 8 =
      mappedBytes (p.view t) (state.frame+word j) 8 := by
  apply mapped_equal
  intro k hk
  apply congrArg (fun x : Option (BitVec 8) => x.getD 0)
  apply patchWord_outside
  intro l hl eq
  rw [← b.contiguous _ (scratch b i hi align) l hl] at eq
  have same := b.stackDistinct (j+k) (by omega) (i+l) (by omega)
    (by simpa [word,BitVec.ofNat_add,BitVec.add_assoc] using eq)
  omega

end Libp2p.ShellListen.RISCV64
