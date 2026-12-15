import Proofs.OnStreamCloseARM64Ready
import Proofs.PBBytesARM64Segments
import Proofs.PBBytesSpan
import Proofs.PeerEvictARM64Memory
namespace Libp2p.PBBytes.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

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




theorem loaded (e : CallBoundary b s q) (st : Stable (owned s q) s.mem n) : HasImage b n :=
  image_transport e.code (fun j => st.2.2.2 _ (fun hx => (e.separate _ hx).1 ⟨j,rfl⟩))


theorem initial (s : State) (q : Request) : Stable (owned s q) s.mem s.mem :=
  Stable.refl _ _

theorem byteStable {m n : Memory} {P : Word → Prop} (h : Stable P m n)
    {a : Word} (ha : P a) (x : Byte) : Stable P m (n.write8 a x) := by
  refine ⟨fun p => (write8_perm _ _ _ _).trans (h.1 p),
    fun _ _ r => PeerEvict.ARM64.writeByteReadable _ _ _ (h.2.1 _ _ r),
    fun p k => by rw [← h.2.2.1]; simp only [Memory.canWrite,write8_allPerm],?_⟩
  exact fun p out => (PeerEvict.ARM64.cellByteWrite n a p x (fun e => out (e.symm ▸ ha))).trans (h.2.2.2 _ out)

def Kept (s t : State) := ambient t = ambient s ∧
  ∀ i : BitVec 5, 16 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

theorem keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
    i ≠ j := by intro eq; subst i; omega


theorem testSmall (x : Word) :
    (AddWithCarry64 x (~~~128) true).2.c = !decide (x.toNat < 128) := by
  change (VarintLength.ARM64.compareFlags x 128).c = _
  rw [OnStreamClose.ARM64.carry]
  simp [BitVec.lt_def]

def Held (s t : State) (q : Request) (pc a d v : Word) :=
  t.pc = pc ∧ t.status = .Running ∧ Kept s t ∧
  t.readReg64 .x0 = ptr s ∧ t.readReg64 .x1 = a ∧ t.readReg64 .x2 = dest (input s) q ∧
  t.readReg64 .x3 = out s ∧ t.readReg64 .x4 = d ∧ t.readReg64 .x5 = v

def Writable (s : State) (q : Request) (a : Word) :=
  owned s q a ∧ s.mem.canWrite a 1 = true
def Readable (s : State) (q : Request) (a : Word) :=
  ¬owned s q a ∧ s.mem.canRead a 1 = true

theorem writable (e : CallBoundary b s q) :
    Span (Writable s q) (dest (input s) q) q.total :=
  fun i hi => ⟨.inl ⟨⟨i,hi⟩,rfl⟩,e.frameW i hi⟩

theorem readable (e : CallBoundary b s q) :
    Span (Readable s q) (source (arg s) q) q.count :=
  fun i hi => ⟨e.borrowed i hi,e.frameR i hi⟩

theorem sizeValue (e : CallBoundary b s q) (h : Stable (owned s q) s.mem n) :
    n.read64 (ptr s + 8) = q.value := by
  refine Eq.trans (h.read64 ?_) e.fields.2.1
  intro i hi
  simpa [PeerEvict.ARM64.address,address,word,BitVec.ofNat_add,BitVec.add_assoc] using e.request (8 + i) (by omega)

end Libp2p.PBBytes.ARM64
