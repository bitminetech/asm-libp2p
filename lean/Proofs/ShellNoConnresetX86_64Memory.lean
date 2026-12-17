import Proofs.ShellNoConnresetX86_64Segments
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.ShellNoConnreset.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u v : Cpu} {prior mode : Bool} {rc err : BitVec 32} {last : Option (BitVec 32)}

theorem loaded {n : Mem} (e : Boundary r b s) (h : Stable (privateBytes s) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩

theorem slotAddress (s : Cpu) (i : Nat) :
    link s + word (i+8) = frame s + word i := by
  simp [link,word,BitVec.ofNat_add,BitVec.sub_eq_add_neg,BitVec.add_assoc,
    BitVec.add_comm (BitVec.ofNat 64 i) 8#64]
  rw [← BitVec.add_assoc];simp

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

def slot1 (s : Cpu) := s.mem.writeSize .q (link s + word 40) 0

theorem stable1 (s : Cpu) : Stable (privateBytes s) s.mem (slot1 s) := by
  have same : Stable (privateBytes s) s.mem s.mem := fun _ _ => rfl
  apply same.word
  intro a h
  refine .inr (.inr ⟨32,by decide,?_⟩)
  rw [← slotAddress s 32]
  exact h

def slot2 (s : Cpu) := (slot1 s).writeSize .q (link s + word 48) 0

theorem stable2 (s : Cpu) : Stable (privateBytes s) s.mem (slot2 s) := by
  have same : Stable (privateBytes s) s.mem (slot1 s) := stable1 s
  apply same.word
  intro a h
  refine .inr (.inr ⟨40,by decide,?_⟩)
  rw [← slotAddress s 40]
  exact h

def slot3 (s : Cpu) := (slot2 s).writeSize .q (link s + word 64) 0

theorem stable3 (s : Cpu) : Stable (privateBytes s) s.mem (slot3 s) := by
  have same : Stable (privateBytes s) s.mem (slot2 s) := stable2 s
  apply same.word
  intro a h
  refine .inr (.inr ⟨56,by decide,?_⟩)
  rw [← slotAddress s 56]
  exact h

def slot4 (s : Cpu) := (slot3 s).writeSize .q (link s + word 72) 0

theorem stable4 (s : Cpu) : Stable (privateBytes s) s.mem (slot4 s) := by
  have same : Stable (privateBytes s) s.mem (slot3 s) := stable3 s
  apply same.word
  intro a h
  refine .inr (.inr ⟨64,by decide,?_⟩)
  rw [← slotAddress s 64]
  exact h

def slot5 (s : Cpu) := (slot4 s).writeSize .q (link s + word 80) 0

theorem stable5 (s : Cpu) : Stable (privateBytes s) s.mem (slot5 s) := by
  have same : Stable (privateBytes s) s.mem (slot4 s) := stable4 s
  apply same.word
  intro a h
  refine .inr (.inr ⟨72,by decide,?_⟩)
  rw [← slotAddress s 72]
  exact h

def slot6 (s : Cpu) := (slot5 s).writeSize .q (link s + word 56) (link s + word 84)

theorem stable6 (s : Cpu) : Stable (privateBytes s) s.mem (slot6 s) := by
  have same : Stable (privateBytes s) s.mem (slot5 s) := stable5 s
  apply same.word
  intro a h
  refine .inr (.inr ⟨48,by decide,?_⟩)
  rw [← slotAddress s 48]
  exact h

def pushed (b : Val) (s : Cpu) := (slot6 s).writeSize .q (link s) (b+65)

theorem callFrame (b : Val) (s : Cpu) : Stable (privateBytes s) s.mem (pushed b s) :=
  (stable6 s).word (fun _ h => .inl h)

theorem read40 (b : Val) (s : Cpu) :
    (pushed b s).readSize .q (link s+word 40) = 0 := by
  have keep := earlier (slot6 s) (link s) (b+65) 40 0 (by decide) (by decide) (by decide)
  simp only [show word 0 = 0#64 by rfl,BitVec.add_zero] at keep
  refine keep.trans ?_
  refine (earlier (slot5 s) (link s) (link s + word 84) 40 56 (by decide) (by decide) (by decide)).trans ?_
  refine (earlier (slot4 s) (link s) 0 40 80 (by decide) (by decide) (by decide)).trans ?_
  refine (earlier (slot3 s) (link s) 0 40 72 (by decide) (by decide) (by decide)).trans ?_
  refine (earlier (slot2 s) (link s) 0 40 64 (by decide) (by decide) (by decide)).trans ?_
  refine (earlier (slot1 s) (link s) 0 40 48 (by decide) (by decide) (by decide)).trans ?_
  exact readStored _ _ _

theorem read48 (b : Val) (s : Cpu) :
    (pushed b s).readSize .q (link s+word 48) = 0 := by
  have keep := earlier (slot6 s) (link s) (b+65) 48 0 (by decide) (by decide) (by decide)
  simp only [show word 0 = 0#64 by rfl,BitVec.add_zero] at keep
  refine keep.trans ?_
  refine (earlier (slot5 s) (link s) (link s + word 84) 48 56 (by decide) (by decide) (by decide)).trans ?_
  refine (earlier (slot4 s) (link s) 0 48 80 (by decide) (by decide) (by decide)).trans ?_
  refine (earlier (slot3 s) (link s) 0 48 72 (by decide) (by decide) (by decide)).trans ?_
  refine (earlier (slot2 s) (link s) 0 48 64 (by decide) (by decide) (by decide)).trans ?_
  exact readStored _ _ _

theorem read64 (b : Val) (s : Cpu) :
    (pushed b s).readSize .q (link s+word 64) = 0 := by
  have keep := earlier (slot6 s) (link s) (b+65) 64 0 (by decide) (by decide) (by decide)
  simp only [show word 0 = 0#64 by rfl,BitVec.add_zero] at keep
  refine keep.trans ?_
  refine (earlier (slot5 s) (link s) (link s + word 84) 64 56 (by decide) (by decide) (by decide)).trans ?_
  refine (earlier (slot4 s) (link s) 0 64 80 (by decide) (by decide) (by decide)).trans ?_
  refine (earlier (slot3 s) (link s) 0 64 72 (by decide) (by decide) (by decide)).trans ?_
  exact readStored _ _ _

theorem read72 (b : Val) (s : Cpu) :
    (pushed b s).readSize .q (link s+word 72) = 0 := by
  have keep := earlier (slot6 s) (link s) (b+65) 72 0 (by decide) (by decide) (by decide)
  simp only [show word 0 = 0#64 by rfl,BitVec.add_zero] at keep
  refine keep.trans ?_
  refine (earlier (slot5 s) (link s) (link s + word 84) 72 56 (by decide) (by decide) (by decide)).trans ?_
  refine (earlier (slot4 s) (link s) 0 72 80 (by decide) (by decide) (by decide)).trans ?_
  exact readStored _ _ _

theorem read80 (b : Val) (s : Cpu) :
    (pushed b s).readSize .q (link s+word 80) = 0 := by
  have keep := earlier (slot6 s) (link s) (b+65) 80 0 (by decide) (by decide) (by decide)
  simp only [show word 0 = 0#64 by rfl,BitVec.add_zero] at keep
  refine keep.trans ?_
  refine (earlier (slot5 s) (link s) (link s + word 84) 80 56 (by decide) (by decide) (by decide)).trans ?_
  exact readStored _ _ _

theorem read56 (b : Val) (s : Cpu) :
    (pushed b s).readSize .q (link s+word 56) = link s+word 84 := by
  have keep := earlier (slot6 s) (link s) (b+65) 56 0 (by decide) (by decide) (by decide)
  simp only [show word 0 = 0#64 by rfl,BitVec.add_zero] at keep
  refine keep.trans ?_
  exact readStored _ _ _

end Libp2p.ShellNoConnreset.X86_64
