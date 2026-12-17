import Proofs.ShellConnEventReference
import Proofs.ShellDropARM64LinuxSegments
import Models.ShellDropARM64LinuxTrace
import Proofs.PeerEvictARM64Memory
namespace Libp2p.ShellDrop.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory} {l : Lease} {q : Request}
open ShellConnEvent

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




theorem widen {P Q : Word → Prop} (h : Stable P m n) (sub : ∀ a, P a → Q a) : Stable Q m n :=
  ⟨h.1,h.2.1,h.2.2.1,fun a ha => h.2.2.2 a (fun hp => ha (sub a hp))⟩

theorem thenWrite {P : Word → Prop} {o : Memory} (h : Stable P m n) (g : Stable P n o) : Stable P m o :=
  ⟨fun a => (g.1 a).trans (h.1 a),fun a k ha => g.2.1 _ _ (h.2.1 a k ha),
    fun a k => (g.2.2.1 a k).trans (h.2.2.1 a k),
    fun a ha => (g.2.2.2 a ha).trans (h.2.2.2 a ha)⟩

theorem loaded (e : Boundary b s l q) (h : Stable (owned s q) s.mem n) : HasImage b n :=
  image_transport e.code fun j => h.2.2.2 _ fun a => (e.separate _ a).1 ⟨j,rfl⟩

def Retained (s t : State) : Prop :=
  (∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat ≤ 29 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
  (∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (t.readVReg128 i).setWidth 64 = (s.readVReg128 i).setWidth 64) ∧
  t.tpidrEl0 = s.tpidrEl0


theorem initialOK (s : State) (q : Request) : Stable (owned s q) s.mem (s.mem) :=
  Stable.refl _ _

theorem preserve (ok : Fits q) (h : Stable (owned s q) s.mem m)
    {p v : Word} (whereTo : Output s q p) :
    Stable (owned s q) s.mem (m.write64 p v) :=
  h.word (fun _ hp => .inr ⟨ok, p, whereTo, hp⟩)

theorem resultOK (e : Boundary b s l q) : Stable (owned s q) s.mem (result s q) := by
  by_cases ok : Fits q
  · have h0 := initialOK s q
    have h1 := preserve (p:=(events s+16)) (v:=(word q.count+32)) ok h0 .w0
    have h2 := preserve (p:=(dest (events s) q)) (v:=32) ok h1 .w1
    have h3 := preserve (p:=(dest (events s) q+8)) (v:=6) ok h2 .w2
    have h4 := preserve (p:=(dest (events s) q+16)) (v:=q.handle) ok h3 .w3
    have h5 := preserve (p:=(dest (events s) q+24)) (v:=q.value) ok h4 .w4
    have h6 := preserve (p:=(entry s)) (v:=(-1)) ok h5 .w5
    have h7 := preserve (p:=(entry s+16)) (v:=0) ok h6 .w6
    have h8 := preserve (p:=(entry s+24)) (v:=0) ok h7 .w7
    simpa only [result, commit, appendRecord, ok, if_true, count_eq ok, record, Request.length,
      e.closed] using h8
  · simpa only [result, commit, ok, if_false] using initialOK s q

theorem borrowed (e : Boundary b s l q) {p v : Word} (f : Field s l q p v) :
    (s.mem).canRead p 8 = true ∧ (s.mem).read64 p = v := by
  exact ⟨e.read _ _ f,e.fields _ _ f⟩

end Libp2p.ShellDrop.ARM64.Linux
