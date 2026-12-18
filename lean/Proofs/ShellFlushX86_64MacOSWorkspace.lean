import Proofs.ShellFlushX86_64MacOSSend
namespace Libp2p.ShellFlush.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {τ : Word} {q : ShellConnEvent.Request} {l : ShellDrop.Lease}


def Protected (s : Cpu) (x : Word) :=
  ∃ j : Nat, 104 ≤ j ∧ j+8 ≤ 152 ∧ Region (frame s+word j) 8 x

def Workspace (τ : Word) (s : Cpu) (x : Word) := temporary τ s x ∧ ¬Protected s x

theorem saved.keep {P : Word → Prop} (h : saved s m) (st : Stable P m n)
    (sep : ∀ x, P x → ¬Protected s x) : saved s n := by
  have field (j : Nat) (lo : 104 ≤ j) (hi : j+8 ≤ 152) :
      n.readSize .q (frame s+word j) = m.readSize .q (frame s+word j) :=
    fixed st (fun x hit w => sep x w ⟨j,lo,hi,hit⟩)
  unfold saved
  rw [field 144 (by decide) (by decide),
      field 136 (by decide) (by decide),
      field 128 (by decide) (by decide),
      field 120 (by decide) (by decide),
      field 112 (by decide) (by decide),
      field 104 (by decide) (by decide)]
  exact h

theorem protectSlot (s : Cpu) (j : Nat) (hi : j+8 ≤ 152) :
    ∀ x, Region (frame s+word j) 8 x → temporary τ s x :=
  stackSlot (τ:=τ) s j hi

theorem spaceSlot (s : Cpu) (j : Nat) (lo : 48 ≤ j) (hi : j+8 ≤ 96) :
    ∀ x, Region (frame s+word j) 8 x → Workspace τ s x := by
  intro x hit
  refine ⟨stackSlot (τ:=τ) s j (by omega) x hit,?_⟩
  rintro ⟨k,left,right,inside⟩
  exact apart (by omega : j+8 ≤ 256) (by omega : k+8 ≤ 256) (by omega) hit inside

theorem Good.temp {old : Mem} (h : Good τ s q old m) (st : Stable (Workspace τ s) m n) :
    Good τ s q old n :=
  ⟨thenWrite h.stable (widen st (fun _ hit => .inl hit.1)),
    fun x away => (st x (fun hit => away hit.1)).trans (h.same x away),
    h.save.keep st (fun _ hit => hit.2)⟩

theorem tempOnly (st : Stable (Workspace τ s) m n) : Stable (temporary τ s) m n :=
  widen st (fun _ hit => hit.1)

theorem below (s : Cpu) : ∀ x, Region (low s) 56 x → Workspace τ s x := by
  intro x hit
  constructor
  · left
    apply slice (p:=low s) (k:=0) (n:=56) (c:=208) (by decide)
    simpa [word] using hit
  · rintro ⟨j,hj,top,inside⟩
    have shift : frame s+word j = low s+word (56+j) := by
      simp [low,word,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.sub_add_cancel]
    rw [shift] at inside
    obtain ⟨m,hm,rfl⟩ := hit
    obtain ⟨n,hn,eq⟩ := inside
    simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
    have z := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat] at z
    omega

theorem linkInside (s : Cpu) : ∀ x, Region (link s) 8 x → Workspace τ s x := by
  intro x hit
  apply below
  have addr : link s = low s + word 48 := by simp [link,low,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rw [addr] at hit
  exact slice (k:=48) (by decide) hit

theorem push (s : Cpu) (m : Mem) (back : Word) :
    Stable (Workspace τ s) m (store m (link s) back) := by
  unfold store
  exact (reflStable (Workspace τ s) m).word (v:=back) (linkInside s)

theorem tlsInside (e : Boundary r τ b s q l) : ∀ x, Region τ 4 x → Workspace τ s x := by
  intro x hit
  refine ⟨.inr hit,?_⟩
  rintro ⟨j,lo,hi,inside⟩
  apply e.errnoFree x hit
  have addr : frame s+word j = low s+word (56+j) := by
    simp [low,word,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.sub_add_cancel]
  rw [addr] at inside
  exact slice (by omega) inside

end Libp2p.ShellFlush.X86_64.MacOS
