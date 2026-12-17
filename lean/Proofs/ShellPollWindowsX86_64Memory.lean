import Proofs.ShellPollWindowsX86_64Segments
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.ShellPollWindows.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u v : Cpu} {rc : BitVec 32}

theorem loaded {n : Mem} (e : Boundary r b s) (h : Stable (owned s) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩

theorem inside {op : Request} {p : Word} (h : changed op p) : records op p := by
  obtain ⟨i,hi,h|h⟩ := h
  · exact ⟨16*i+10,by omega,h⟩
  · exact ⟨16*i+11,by omega,h⟩

def locals (s : Cpu) (a : Val) := Region (link s) 8 a ∨ Region (frame s) 32 a
def saved (s : Cpu) := s.mem.writeSize .q (frame s+32) (output s)
def prepared (s : Cpu) := (saved s).writeSize .q (frame s+40) (initial s).timeout
def pushed (b : Val) (s : Cpu) := (prepared s).writeSize .q (link s) (b+28)

theorem broad {m : Mem} (h : Stable (privateBytes s) s.mem m) : Stable (owned s) s.mem m :=
  fun a ha => h a (fun p => ha (.inl p))

theorem stable1 (s : Cpu) : Stable (privateBytes s) s.mem (saved s) :=
  (show Stable (privateBytes s) s.mem s.mem from fun _ _ => rfl).word
    (fun _ h => .inr (.inr (.inl h)))

theorem stable2 (s : Cpu) : Stable (privateBytes s) s.mem (prepared s) :=
  (stable1 s).word (fun _ h => .inr (.inr (.inr h)))

theorem stable3 (b : Val) (s : Cpu) : Stable (privateBytes s) s.mem (pushed b s) :=
  (stable2 s).word (fun _ h => .inl h)

theorem source {p : Word} {m : Mem} (e : Boundary r b s)
    (h : Stable (privateBytes s) s.mem m)
    (hp : p ∈ [countPtr s,timeoutPtr s]) : m.readSize .q p = s.mem.readSize .q p :=
  h.read (fun _ hit hs => e.sources p hp _ hit (.inl hs))

theorem slotsOutside (s : Cpu) (i : Nat) (lo : 32 ≤ i) (hi : i ≤ 40)
    (a : Val) (hit : Region (frame s+word i) 8 a) : ¬locals s a := by
  obtain ⟨x,hx,rfl⟩ := hit
  rintro (⟨j,hj,h⟩|⟨j,hj,h⟩)
  · have eq : frame s = link s + word 8 := (BitVec.sub_add_cancel _ _).symm
    rw [eq] at h
    simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at h
    have z := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at z
    omega
  · simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at h
    have z := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at z
    omega

theorem earlier (m : Mem) (p v : Val) (i j : Nat) (hi : i+8 ≤ 96) (hj : j+8 ≤ 96)
    (apart : i+8 ≤ j ∨ j+8 ≤ i) :
    (m.writeSize .q (p+word j) v).readSize .q (p+word i) = m.readSize .q (p+word i) := by
  have same : Stable (Region (p+word j) 8) m m := fun _ _ => rfl
  refine (same.word (fun _ h => h)).read ?_
  rintro a ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
  have ne := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at ne
  omega

theorem stackValues (s : Cpu) :
    (prepared s).readSize .q (frame s+32) = output s ∧
    (prepared s).readSize .q (frame s+40) = (initial s).timeout := by
  refine ⟨?_,readStored _ _ _⟩
  exact (earlier (saved s) (frame s) (initial s).timeout 32 40
    (by decide) (by decide) (by decide)).trans (readStored _ _ _)

end Libp2p.ShellPollWindows.X86_64
