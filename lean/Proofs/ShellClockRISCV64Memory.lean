import Proofs.VarintLengthRISCV64Output
import Proofs.ShellClockRISCV64Control
namespace Libp2p.ShellClock.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v : Machine} {base state stop : Address} {q : Samples}

open Libp2p.VarintLength.RISCV64 (patchWord_byte patchByte)
variable {u : Machine} {k n : Nat} {i : Fin 34} {a x : Address}

def Change (p : Placement) (state : Address) (k n : Nat) (u v : Machine) :=
  ∀ z, ¬Affects p state k n z → v.mem[z]? = u.mem[z]?

theorem startFrame (h : t.mem = s.mem) : Frame p state s t := by
  intro z _
  rw [h]

theorem Change.frame (g : Change p state k n t v) (h : Frame p state s t)
    (le : k+n ≤ 56) : Frame p state s v := by
  intro z hz
  apply Eq.trans _ (h z hz)
  apply g
  rintro ⟨j,hj,hj'⟩
  exact hz ⟨k+j,by omega,by simpa only [Nat.zero_add] using hj'⟩

theorem Frame.same (h : Frame p state s t) (m : v.mem = t.mem) : Frame p state s v := by
  intro z hz
  rw [m,h z hz]

theorem Written.same (h : Written p t a x) (m : v.mem = t.mem) : Written p v a x := by
  simpa only [Written, Placement.view, m] using h

theorem Change.retain {d : Nat} (g : Change p state k n t v)
    (b : Boundary p s base state stop) (le : k+n ≤ 56) (fit : d+8 ≤ 56)
    (apart : d+8 ≤ k ∨ k+n ≤ d) (h : Written p t (state+word d) x) :
    Written p v (state+word d) x := by
  intro j hj
  apply Eq.trans _ (h j hj)
  change (v.mem[(p.physical (state + word d + word j)).toNat]?).getD 0 =
    (t.mem[(p.physical (state + word d + word j)).toNat]?).getD 0
  rw [g]
  rintro ⟨r,hr,eq⟩
  have he := BitVec.eq_of_toNat_eq eq
  rw [BitVec.add_assoc,← BitVec.ofNat_add] at he
  have := b.distinct (k+r) (by omega) (d+j) (by omega) he
  omega

theorem patchOutside (s : Machine) (physical value : Address) (other : Nat)
    (apart : ∀ i < 8, other ≠ (physical + word i).toNat) :
    (patchWord s physical value).mem[other]? = s.mem[other]? := by
  unfold patchWord
  generalize hx : List.range 8 = indices
  have valid : ∀ i ∈ indices, i < 8 := by rw [← hx]; simp
  clear hx
  induction indices generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun j member => valid j (by simp [member]))]
    have neq : (physical + BitVec.ofNat 64 i).toNat ≠ other :=
      fun same => apart i (valid i (by simp)) same.symm
    simp only [patchByte, Std.ExtHashMap.getElem?_insert, beq_iff_eq, neq, if_false]


theorem storedWord (b : Boundary p s base state stop) (d : Nat)
    (slot : Slot state (state+word d))
    (m : v.mem = (store p t (state+word d) x).mem) :
    Change p state d 8 t v ∧ Written p v (state+word d) x := by
  constructor
  · intro z hz
    rw [m]
    apply patchOutside
    intro j hj equal
    apply hz
    refine ⟨j,hj,?_⟩
    rw [word,BitVec.ofNat_add,← BitVec.add_assoc,b.contiguous _ slot j hj]
    exact equal.symm
  · intro j hj
    have h := patchWord_byte t (p.physical (state+word d)) x j hj
    change v.mem = (patchWord t (p.physical (state+word d)) x).mem at m
    rw [← b.contiguous _ slot j hj,← m] at h
    change (v.mem[(p.physical (state+word d+word j)).toNat]?).getD 0 = _
    rw [h]
    rfl

theorem stamp (b : Boundary p s base state stop) (h : Frame p state s t)
    (m : v.mem = (store p (store p t (state+40) x) state (x/1000)).mem) :
    Frame p state s v ∧ Written p v (state+40) x ∧ Written p v state (x/1000) := by
  let u := store p t (state+40) x
  obtain ⟨w40,r40⟩ := storedWord (v:=u) (t:=t) (x:=x) b 40 .us rfl
  have mm : v.mem = (store p u (state + word 0) (x/1000)).mem := by simpa [word,u] using m
  obtain ⟨w0,r0⟩ := storedWord b 0 (by simpa [word] using (Slot.ms (state:=state))) mm
  refine ⟨w0.frame (w40.frame h (by decide)) (by decide),?_,by simpa [word] using r0⟩
  exact w0.retain (d:=40) b (by decide) (by decide) (by decide) r40

theorem resume {j : Fin 34} (b : Boundary p s base state stop) (l : Live p s base u i)
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset)
    (r : Reply p base state u v q i) : Live p s base v j := by
  refine ⟨l.stable.trans r.stable,?_,?_⟩
  · intro d hd
    apply Eq.trans _ (l.image d hd)
    change (v.mem[(p.physical (base+word d)).toNat]?).getD 0 =
      (u.mem[(p.physical (base+word d)).toNat]?).getD 0
    rw [r.outside]
    rintro ⟨k,hk,he⟩
    have len : image.length ≤ executableExtent := by decide +kernel
    split at hk <;> exact b.codeApart d (by omega) (8+k) (by omega) (BitVec.eq_of_toNat_eq he).symm
  · rw [r.pc,sequentialTarget,sitePC,sitePC,BitVec.add_assoc,← BitVec.ofNat_add,next]

theorem Reply.change (r : Reply p base state u v q i) :
    Change p state 8 (if i.val = 27 then 32 else 16) u v := r.outside

theorem retainTimes (b : Boundary p s base state stop) (g : Change p state k n t v)
    (bound : 8 ≤ k ∧ k+n ≤ 40)
    (us : Written p t (state+40) x) (ms : Written p t state (x/1000)) :
    Written p v (state+40) x ∧ Written p v state (x/1000) := by
  refine ⟨g.retain (d:=40) b (by omega) (by decide) (by omega) us,?_⟩
  have a : Written p t (state+word 0) (x/1000) := by simpa [word] using ms
  simpa [word] using g.retain (d:=0) b (by omega) (by decide) (by omega) a

end Libp2p.ShellClock.RISCV64
