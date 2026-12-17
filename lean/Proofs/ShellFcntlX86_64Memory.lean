import Proofs.ShellFcntlX86_64Segments
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.ShellFcntl.X86_64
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

def saved (s : Cpu) := s.mem.writeSize .q (frame s) (output s)
def pushed (b : Val) (s : Cpu) := (saved s).writeSize .q (link s) (b+24)

theorem stable1 (s : Cpu) : Stable (privateBytes s) s.mem (saved s) :=
  (show Stable (privateBytes s) s.mem s.mem from fun _ _ => rfl).word (fun _ h => .inr h)

theorem stable2 (b : Val) (s : Cpu) : Stable (privateBytes s) s.mem (pushed b s) :=
  (stable1 s).word (fun _ h => .inl h)

theorem broad {m : Mem} (h : Stable (privateBytes s) s.mem m) : Stable (owned s) s.mem m :=
  fun a ha => h a (fun p => ha (.inl p))

theorem source {p : Word} {m : Mem} (e : Boundary r b s)
    (h : Stable (privateBytes s) s.mem m)
    (hp : p ∈ [socketPtr s,commandPtr s,valuePtr s]) : m.readSize .q p = s.mem.readSize .q p :=
  h.read (fun _ hit hs => e.sources p hp _ hit (.inl hs))

theorem stackValue (b : Val) (s : Cpu) :
    (pushed b s).readSize .q (frame s) = output s := by
  have same : Stable (Region (link s) 8) (saved s) (saved s) := fun _ _ => rfl
  have h : Stable (Region (link s) 8) (saved s) (pushed b s) := same.word (fun _ x => x)
  refine (h.read ?_).trans (readStored _ _ _)
  rintro a ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩
  have z : frame s = link s + word 8 := (BitVec.sub_add_cancel _ _).symm
  rw [z,BitVec.add_assoc,BitVec.add_right_inj,← BitVec.ofNat_add] at eq
  have ne := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at ne
  omega

end Libp2p.ShellFcntl.X86_64
