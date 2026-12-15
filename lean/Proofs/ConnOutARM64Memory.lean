import Proofs.ConnOutARM64Stage
import Proofs.ConnOutFrame

namespace Libp2p.ConnOut.ARM64
open Arm64
open MsPut.ARM64 (Contains)
open SeenFind (subrange)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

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


theorem MsPutImage {base : Word} {m n : Memory} (image : MsPut.ARM64.HasImage base m)
    (equal : ∀ j : Fin (4 * MsPut.ARM64.words.length),
      n.cells (base + BitVec.ofNat 64 j.val) = m.cells (base + BitVec.ofNat 64 j.val)) :
    MsPut.ARM64.HasImage base n := by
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


theorem NoiseOutImage {base : Word} {m n : Memory} (image : NoiseOut.ARM64.HasImage base m)
    (equal : ∀ j : Fin (4 * NoiseOut.ARM64.words.length),
      n.cells (base + BitVec.ofNat 64 j.val) = m.cells (base + BitVec.ofNat 64 j.val)) :
    NoiseOut.ARM64.HasImage base n := by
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



variable {b : Word} {s : State} {q : Request} {m n : Memory} {P : Word → Prop}

theorem frameWord (s : State) (i : Nat) (bound : i+8 ≤ 176) {a : Word}
    (h : Contains (address (frame s) i) 8 a) : stackByte s a := subrange i bound h

theorem stageByte (s : State) {a : Word} (h : Contains (frame s+32) 144 a) :
    stackByte s a := subrange 32 (by decide) h

theorem stackRW (e : CallBoundary b s q) (i : Nat) (h : i+8 ≤ 176) :
    s.mem.canRead (address (frame s) i) 8 = true ∧ s.mem.canWrite (address (frame s) i) 8 = true :=
  e.rw _ _ (fun j => .inl (frameWord s i h ⟨j,rfl⟩))

theorem connRW (e : CallBoundary b s q) (i : Nat) (h : i+8 ≤ 1680) :
    s.mem.canRead (address (s.readReg64 .x0) i) 8 = true ∧
      s.mem.canWrite (address (s.readReg64 .x0) i) 8 = true :=
  e.rw _ _ (fun j => .inr (subrange i h (show Contains _ 8 _ from ⟨j,rfl⟩)))

theorem spillStable (s : State) : Stable (stackByte s) s.mem (spills s) := by
  have z : address (frame s) 0 = frame s := by simp [address]
  apply Stable.word
  · apply (Stable.refl _ _).word
    exact fun a ha => frameWord s 0 (by decide) (by rwa [z])
  exact fun a ha => frameWord s 8 (by decide) ha

theorem savedStable (s : State) : Stable (stackByte s) s.mem (saved s) :=
  (spillStable s).word (fun _ h => frameWord s 16 (by decide) h)

theorem stageStable (v : Valid q) (s : State) :
    Stable (Contains (frame s+32) 144) (saved s) (stage s q) := by
  apply stageChanges Memory.write8 Memory.write64 v (Stable.refl _ _)
  · exact fun _ h _ x a => byteStable h a x
  exact fun _ h _ => h.word (fun _ ⟨j,r⟩ => ⟨⟨j.val,by omega⟩,r⟩)

theorem chain {Q : Word → Prop} {l : Memory} (h : Stable P m n) (g : Stable Q n l)
    (incl : ∀ a, Q a → P a) : Stable P m l :=
  ⟨fun a => (g.1 a).trans (h.1 a),fun a k w => g.2.1 a k (h.2.1 a k w),
    fun a k => (g.2.2.1 a k).trans (h.2.2.1 a k),
    fun _ u => (g.2.2.2 _ (fun y => u (incl _ y))).trans (h.2.2.2 _ u)⟩

theorem stagedStable (v : Valid q) (s : State) : Stable (stackByte s) s.mem (stage s q) :=
  chain (savedStable s) (stageStable v s) (fun _ => stageByte s)

theorem loaded (e : CallBoundary b s q) (h : Stable P s.mem n)
    (incl : ∀ a, P a → stackByte s a ∨ connByte s a) : HasImage b n :=
  image_transport e.code fun j => h.2.2.2 _ fun ha =>
    (e.separate _ (incl _ ha)).1 ⟨j,rfl⟩

theorem frameAlignment (e : CallBoundary b s q) : (frame s).toNat % 16 = 0 := by
  have := e.stackAlignment
  have := e.space
  simp [frame, BitVec.toNat_sub]
  omega

theorem frameBound (e : CallBoundary b s q) : (frame s).toNat + 176 ≤ 2^64 := by
  have := e.space
  simp [frame, BitVec.toNat_sub]
  omega

end Libp2p.ConnOut.ARM64
