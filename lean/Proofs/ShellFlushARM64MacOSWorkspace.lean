import Proofs.ShellFlushARM64MacOSSend
namespace Libp2p.ShellFlush.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {τ : Word} {q : ShellConnEvent.Request} {l : ShellDrop.Lease}


def Protected (s : State) (x : Word) :=
  ∃ j : Nat, 0 ≤ j ∧ j+8 ≤ 64 ∧ Contains (frame s+word j) 8 x

def Workspace (τ : Word) (s : State) (x : Word) := temporary τ s x ∧ ¬Protected s x

theorem saved.keep {P : Word → Prop} (h : saved s m) (st : Stable P m n)
    (sep : ∀ x, P x → ¬Protected s x) : saved s n := by
  have field (j : Nat) (lo : 0 ≤ j) (hi : j+8 ≤ 64) :
      n.read64 (frame s+word j) = m.read64 (frame s+word j) :=
    fixed st (fun x hit w => sep x w ⟨j,lo,hi,hit⟩)
  unfold saved
  rw [field 0 (by decide) (by decide),
      field 8 (by decide) (by decide),
      field 16 (by decide) (by decide),
      field 24 (by decide) (by decide),
      field 32 (by decide) (by decide),
      field 40 (by decide) (by decide),
      field 48 (by decide) (by decide),
      field 56 (by decide) (by decide)]
  exact h

theorem protectSlot (s : State) (j : Nat) (hi : j+8 ≤ 144) :
    ∀ x, Contains (frame s+word j) 8 x → temporary τ s x :=
  stackSlot (τ:=τ) s j hi

theorem spaceSlot (s : State) (j : Nat) (lo : 96 ≤ j) (hi : j+8 ≤ 144) :
    ∀ x, Contains (frame s+word j) 8 x → Workspace τ s x := by
  intro x hit
  refine ⟨stackSlot (τ:=τ) s j (by omega) x hit,?_⟩
  rintro ⟨k,left,right,inside⟩
  exact apart (by omega : j+8 ≤ 256) (by omega : k+8 ≤ 256) (by omega) hit inside

theorem Good.temp {old : Memory} (h : Good τ s q old m) (st : Stable (Workspace τ s) m n) :
    Good τ s q old n :=
  ⟨thenWrite h.stable (widen st (fun _ hit => .inl hit.1)),
    fun x away => (st.2.2.2 x (fun hit => away hit.1)).trans (h.same x away),
    h.save.keep st (fun _ hit => hit.2)⟩

theorem tempOnly (st : Stable (Workspace τ s) m n) : Stable (temporary τ s) m n :=
  widen st (fun _ hit => hit.1)

theorem below (s : State) : ∀ x, Contains (low s) 16 x → Workspace τ s x := by
  intro x hit
  constructor
  · left
    apply slice (p:=low s) (k:=0) (n:=16) (c:=160) (by decide)
    simpa [word] using hit
  · rintro ⟨j,hj,top,inside⟩
    have shift : frame s+word j = low s+word (16+j) := by
      simp [low,word,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.sub_add_cancel]
    rw [shift] at inside
    obtain ⟨⟨m,hm⟩,rfl⟩ := hit
    obtain ⟨⟨n,hn⟩,eq⟩ := inside
    simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
    have z := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat] at z
    omega

theorem tlsInside (e : Boundary τ b s q l) : ∀ x, Contains τ 4 x → Workspace τ s x := by
  intro x hit
  refine ⟨.inr hit,?_⟩
  rintro ⟨j,lo,hi,inside⟩
  apply e.errnoFree x hit
  have addr : frame s+word j = low s+word (16+j) := by
    simp [low,word,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.sub_add_cancel]
  rw [addr] at inside
  exact slice (by omega) inside

end Libp2p.ShellFlush.ARM64.MacOS
