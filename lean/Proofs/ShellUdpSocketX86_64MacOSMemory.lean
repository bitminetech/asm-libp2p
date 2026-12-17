import Proofs.ShellUdpSocketX86_64MacOSSegments
import Models.ShellUdpSocketX86_64MacOSBoundary
import Proofs.PeerEvictX86_64Memory
import Proofs.ShellPrepareX86_64Equal
namespace Libp2p.ShellUdpSocket.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {τ : Word} {b : Word} {s t u v : Cpu} {m n : Mem} {fd : Word} {err : Code}

theorem loaded {n : Mem} (e : Boundary r τ b s) (h : Stable (owned τ s) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩


def saved (s : Cpu) := s.mem.writeSize .q (slot s) (context s)
def pushed (s : Cpu) (m : Mem) (pc : Word) := m.writeSize .q (outerLink s) pc
def Saved (τ : Word) (s : Cpu) (m : Mem) :=
  Stable (owned τ s) s.mem m ∧ m.readSize .q (slot s) = context s

theorem startSaved (τ : Word) (s : Cpu) : Saved τ s (saved s) :=
  ⟨(show Stable (owned τ s) s.mem s.mem from fun _ _ => rfl).word (fun _ a => .inl a),readStored _ _ _⟩

theorem Saved.next (e : Boundary r τ b s) (h : Saved τ s m) (g : Stable (transient τ s) m n) :
    Saved τ s n := by
  refine ⟨?_,(g.read (fun _ inside => e.stackFree _ inside)).trans h.2⟩
  exact fun p hp => (g p (fun a => hp (.inr a))).trans (h.1 p hp)

theorem pushOK (τ : Word) (s : Cpu) (m : Mem) (pc : Word) : Stable (work τ s) m (pushed s m pc) :=
  (show Stable (work τ s) m m from fun _ _ => rfl).word (fun _ a => .inr ((.inl a)))

theorem held (e : Boundary r τ b s) (g : Stable (work τ s) m n) :
    n.readSize .q (context s) = m.readSize .q (context s) :=
  g.read fun _ ha => (e.independent _ ha).2

theorem geometry (s : Cpu) : outerLink s + 8 = frame s := by
  simp [outerLink,BitVec.sub_eq_add_neg,BitVec.add_assoc]


def Stored (τ : Word) (s : Cpu) (m : Mem) (fd : Word) :=
  Saved τ s m ∧ m.readSize .q (context s) = fd

theorem Saved.store (e : Boundary r τ b s) (h : Saved τ s m) (value : Word) :
    Stored τ s (m.writeSize .q (context s) value) value :=
  ⟨h.next e ((show Stable (transient τ s) m m from fun _ _ => rfl).word
    (fun _ a => .inl a)),readStored _ _ _⟩

theorem Saved.work (e : Boundary r τ b s) (h : Saved τ s m) (g : Stable (work τ s) m n) :
    Saved τ s n :=
  h.next e (fun p hp => g p (fun a => hp (.inr a)))

theorem Stored.work (e : Boundary r τ b s) (h : Stored τ s m fd) (g : Stable (work τ s) m n) :
    Stored τ s n fd :=
  ⟨h.1.work e g,(held e g).trans h.2⟩


theorem Saved.push (e : Boundary r τ b s) (h : Saved τ s m) (dest : Word) :
    Saved τ s (pushed s m dest) :=
  h.work e (pushOK τ s m dest)

theorem Stored.push (e : Boundary r τ b s) (h : Stored τ s m fd) (dest : Word) :
    Stored τ s (pushed s m dest) fd :=
  h.work e (pushOK τ s m dest)
theorem source {p : Word} {n : Mem} (e : Boundary r τ b s) (h : Stable (owned τ s) s.mem n)
    (hp : p ∈ options s) : n.readSize .q p = s.mem.readSize .q p :=
  h.read (fun _ hit hs => e.sources p hp _ hit hs)

end Libp2p.ShellUdpSocket.X86_64.MacOS
