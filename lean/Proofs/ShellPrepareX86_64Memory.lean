import Proofs.ShellFcntlX86_64Equal
import Proofs.ShellPrepareX86_64Segments
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.ShellPrepare.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u v : Cpu} {first : Bool} {rc err : Code} {mode prior : ShellFcntl.Flags} {last : Option Code}

theorem loaded {n : Mem} (e : Boundary r b s) (h : Stable (owned s) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩

theorem childLoaded {n : Mem} (e : Boundary r b s) (h : Stable (owned s) s.mem n) :
    ShellFcntl.X86_64.ImageLoaded (child b) n := by
  unfold ShellFcntl.X86_64.ImageLoaded
  rw [← e.childCode]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.childFree _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩

theorem source {p : Word} {n : Mem} (e : Boundary r b s) (h : Stable (owned s) s.mem n)
    (hp : p ∈ inputs s) : n.readSize .q p = s.mem.readSize .q p :=
  h.read (fun _ hit hs => e.sources p hp _ hit hs)

def savedArg (s : Cpu) := s.mem.writeSize .q (frame s) (requestPtr s)
def saved (s : Cpu) := (savedArg s).writeSize .q (frame s+8) (output s)
def pushed (s : Cpu) (m : Mem) (pc : Word) := m.writeSize .q (link s) pc

theorem argOK (s : Cpu) : Stable (owned s) s.mem (savedArg s) :=
  (show Stable (owned s) s.mem s.mem from fun _ _ => rfl).word (fun _ h => .inl (.inl (.inl h)))

theorem saveOK (s : Cpu) : Stable (owned s) s.mem (saved s) :=
  (argOK s).word (fun _ h => .inl (.inl (.inr h)))

def Saved (s : Cpu) (n : Mem) :=
  Stable (owned s) s.mem n ∧
  n.readSize .q (frame s) = requestPtr s ∧ n.readSize .q (frame s+8) = output s

theorem startSaved (s : Cpu) : Saved s (saved s) := by
  have st : Stable (Region (frame s+8) 8) (savedArg s) (saved s) :=
    (show Stable (Region (frame s+8) 8) (savedArg s) (savedArg s) from fun _ _ => rfl).word (fun _ h => h)
  refine ⟨saveOK s,(st.read ?_).trans (readStored _ _ _),readStored _ _ _⟩
  rintro a ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩
  change frame s + word i = frame s + word 8 + word j at eq
  rw [BitVec.add_assoc,BitVec.add_right_inj,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega

def transient (s : Cpu) (a : Word) := scratch s a ∨ Region (output s) 8 a

theorem Saved.next {m n : Mem} (e : Boundary r b s) (h : Saved s m) (w : Stable (transient s) m n) :
    Saved s n := by
  have same (p : Word) (hp : ∀ a, Region p 8 a → body s a) :
      n.readSize .q p = m.readSize .q p := by
    refine w.read ?_
    rintro a ha (g|g)
    · exact e.stackFree _ (hp _ ha) g
    · exact e.outFree _ g (.inl (hp _ ha))
  refine ⟨?_,(same _ (fun _ a => .inl a)).trans h.2.1,(same _ (fun _ a => .inr a)).trans h.2.2⟩
  intro a ha
  refine (w a ?_).trans (h.1 a ha)
  rintro (g|g)
  · exact ha (.inl (.inr g))
  · exact ha (.inr g)

theorem Saved.push {m : Mem} (e : Boundary r b s) (h : Saved s m) (pc : Word) :
    Saved s (pushed s m pc) :=
  h.next e ((show Stable (transient s) m m from fun _ _ => rfl).word (fun _ g => .inl (.inr g)))

end Libp2p.ShellPrepare.X86_64
