import Proofs.ShellFcntlARM64Equal
import Proofs.ShellPrepareARM64Segments
import Proofs.PeerEvictARM64Memory
import Models.ShellPrepareARM64Contract
namespace Libp2p.ShellPrepare.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u v : State} {m n : Memory} {first : Bool} {rc err : Code} {mode prior : ShellFcntl.Flags} {last : Option Code}

open ShellFcntl.ARM64 (widen thenWrite apart restore)

theorem image_transport {base : Word} {m n : Memory} (image : HasImage base m)
    (equal : ∀ j : Fin (4 * words.length),
      n.cells (base + BitVec.ofNat 64 j.val) = m.cells (base + BitVec.ofNat 64 j.val)) :
    HasImage base n := by
  intro i
  obtain ⟨alignment, execute, bytes⟩ := image i
  have cell (j : Fin 4) :
      n.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) =
      m.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using equal ⟨4 * i.val + j.val, by omega⟩
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change n.cells (_ + 0#64) = m.cells (_ + 0#64) at h0
  change n.cells (_ + 1#64) = m.cells (_ + 1#64) at h1
  change n.cells (_ + 2#64) = m.cells (_ + 2#64) at h2
  change n.cells (_ + 3#64) = m.cells (_ + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨alignment,
    by simpa [Memory.canExec, Memory.allPerm, Memory.perm, Memory.rawPerm, BitVec.add_assoc, h0, h1, h2, h3] using execute,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using bytes⟩

theorem loaded (e : Boundary b s) (h : Stable (owned s) s.mem n) : HasImage b n :=
  image_transport e.code fun j => h.2.2.2 _ fun a => (e.separate _ a).1 ⟨j,rfl⟩

theorem childLoaded (e : Boundary b s) (h : Stable (owned s) s.mem n) :
    ShellFcntl.ARM64.HasImage (child b) n :=
  ShellFcntl.ARM64.image_transport e.childCode fun j =>
    h.2.2.2 _ fun a => (e.childFree _ a).1 ⟨j,rfl⟩

theorem source {p : Word} (e : Boundary b s) (h : Stable (owned s) s.mem n)
    (hp : p ∈ inputs s) : n.read64 p = s.mem.read64 p :=
  h.read64 fun j hj hs => e.sources p hp _ ⟨⟨j,hj⟩,rfl⟩ hs

def savedPair (s : State) :=
  (s.mem.write64 (frame s+16) (s.readReg64 .x29)).write64 (frame s+24) (s.readReg64 .lr)

def saved (s : State) :=
  ((savedPair s).write64 (frame s) (requestPtr s)).write64 (frame s+8) (output s)

theorem pairOK (s : State) : Stable (Contains (frame s) 32) s.mem (savedPair s) :=
  ((Stable.refl (body s) s.mem).word (p:=frame s+16) (v:=s.readReg64 .x29)
    (fun _ a => subrange 16 (by decide) a)).word (fun _ a => subrange 24 (by decide) a)

theorem saveOK (s : State) : Stable (Contains (frame s) 32) s.mem (saved s) :=
  ((pairOK s).word (p:=frame s) (v:=(requestPtr s))
    (fun _ a => subrange (n:=8) 0 (by decide) (by simpa using a))).word
    (fun _ a => subrange 8 (by decide) a)

theorem highWords (s : State) (i : Nat) (lo : 16 ≤ i) (hi : i+8 ≤ 32) :
    (saved s).read64 (frame s+word i) = (savedPair s).read64 (frame s+word i) := by
  have h := Stable.refl (Contains (frame s) 16) (savedPair s)
  have g : Stable (Contains (frame s) 16) (savedPair s) (saved s) :=
    (h.word (p:=frame s) (v:=(requestPtr s))
      (fun _ a => subrange (n:=8) 0 (by decide) (by simpa using a))).word
      (fun _ a => subrange 8 (by decide) a)
  refine g.read64 ?_
  intro j hj
  rintro ⟨⟨k,hk⟩,eq⟩
  change frame s+word i+word j = frame s+word k at eq
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega

theorem stackValues (s : State) :
    (saved s).read64 (frame s+16) = s.readReg64 .x29 ∧
    (saved s).read64 (frame s+24) = s.readReg64 .lr ∧
    (saved s).read64 (frame s) = (requestPtr s) := by
  have zero : frame s + word 0 = frame s := BitVec.add_zero _
  refine ⟨(highWords s 16 (by decide) (by decide)).trans ?_,
    (highWords s 24 (by decide) (by decide)).trans (readWordWrite _ _ _),?_⟩
  · exact (restore (frame s) 16 24 (by decide) (by decide) _).trans (readWordWrite _ _ _)
  · have z := restore (m:=(savedPair s).write64 (frame s) (requestPtr s)) (frame s) 0 8 (by decide) (by decide) (output s)
    rw [zero] at z
    exact z.trans (readWordWrite _ _ _)

theorem geometry (e : Boundary b s) :
    (frame s).toNat % 16 = 0 := by
  have h := e.stackExtent
  have m := e.stackAlignment
  rw [frame,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];change 32 ≤ _;omega)]
  change (s.sp.toNat - 32) % 16 = 0
  omega

theorem wide (h : Stable (body s) s.mem n) : Stable (owned s) s.mem n :=
  widen h (fun _ a => .inl (.inl a))

def Saved (s : State) (n : Memory) :=
  Stable (owned s) s.mem n ∧
  n.read64 (frame s) = requestPtr s ∧ n.read64 (frame s+8) = output s ∧
  n.read64 (frame s+16) = s.readReg64 .x29 ∧ n.read64 (frame s+24) = s.readReg64 .lr

theorem startSaved (s : State) : Saved s (saved s) := by
  obtain ⟨fp,lr,arg⟩ := stackValues s
  exact ⟨wide (saveOK s),arg,readWordWrite _ _ _,fp,lr⟩

def transient (s : State) (a : Word) := scratch s a ∨ Contains (output s) 8 a

theorem Saved.next (e : Boundary b s) (h : Saved s m) (w : Stable (transient s) m n) :
    Saved s n := by
  have same (i : Nat) (hi : i+8 ≤ 32) :
      n.read64 (frame s+word i) = m.read64 (frame s+word i) := by
    refine w.read64 ?_
    intro j hj
    have inside := subrange (n:=8) (cap:=32) (base:=frame s) (p:=frame s+word i+word j) i hi ⟨⟨j,hj⟩,rfl⟩
    rintro (g|g)
    · exact e.stackFree _ inside g
    · exact e.outFree _ g (.inl inside)
  have lo := same 0 (by decide)
  simp [word] at lo
  refine ⟨thenWrite h.1 (widen w ?_),lo.trans h.2.1,(same 8 (by decide)).trans h.2.2.1,
    (same 16 (by decide)).trans h.2.2.2.1,(same 24 (by decide)).trans h.2.2.2.2⟩
  rintro _ (a|a)
  · exact .inl (.inr a)
  · exact .inr a

end Libp2p.ShellPrepare.ARM64
