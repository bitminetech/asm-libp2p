import Proofs.IdxDelX86_64Occupied
namespace Libp2p.IdxDel.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



private theorem aux43 (s : Cpu) (a c d f : Val) (h : 2#64 + c = -36#64) :
    effectWith a c d f 43 s = s.setRipChecked (s.rip - 36#64) := by
  simp only [effectWith,fin43,BitVec.add_assoc,h,BitVec.sub_eq_add_neg]

theorem delta43 (s : Cpu) :
    effect 43 s = s.setRipChecked (s.rip - 36#64) :=
  aux43 s (-34#64) (-38#64) (-29#64) (-51#64) (by decide +kernel)

theorem back43 (b : Val) : b + 148#64 - 36#64 = b + 112#64 := by
  rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,show 148#64 + -36#64 = 112#64 by decide +kernel]

def jump43Trace (b : Val) : List Observation := [⟨b+148,2,none,none⟩]

theorem jump43 (e : Boundary r b s q) {h j : Word}
    (inv : Frame (b+148) s q h j t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (jump43Trace b) u ∧ Frame (b+112) s q h j u ∧ u.mem = t.mem := by
  obtain ⟨pc,live,kept,idx,key,table,stack,hole,cur⟩ := inv
  have im := loaded e st
  have ok : canonical (b+112#64) = true := e.branch 112 (by decide)
  have path := oneStep e (t:=t) 43 (by simpa [offsets] using pc) live im (by simp)
    (by simp [observationAt,permits])
  rw [delta43,pc] at path
  simp [back43] at path
  simp only [Cpu.setRipChecked,ok,ite_true] at path
  have obs : [observationAt t 43] = jump43Trace b := by
    simp [jump43Trace,observationAt,pc]
  rw [obs] at path
  exact ⟨_,path,⟨rfl,live,kept,idx,key,table,stack,hole,cur⟩,rfl⟩

private theorem aux50 (s : Cpu) (a c d f : Val) (h : 2#64 + d = -27#64) :
    effectWith a c d f 50 s = s.setRipChecked (s.rip - 27#64) := by
  simp only [effectWith,fin50,BitVec.add_assoc,h,BitVec.sub_eq_add_neg]

theorem delta50 (s : Cpu) :
    effect 50 s = s.setRipChecked (s.rip - 27#64) :=
  aux50 s (-34#64) (-38#64) (-29#64) (-51#64) (by decide +kernel)

theorem back50 (b : Val) : b + 165#64 - 27#64 = b + 138#64 := by
  rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,show 165#64 + -27#64 = 138#64 by decide +kernel]

def jump50Trace (b : Val) : List Observation := [⟨b+165,2,none,none⟩]

theorem jump50 (e : Boundary r b s q) {h j : Word}
    (inv : Frame (b+165) s q h j t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (jump50Trace b) u ∧ Frame (b+138) s q h j u ∧ u.mem = t.mem := by
  obtain ⟨pc,live,kept,idx,key,table,stack,hole,cur⟩ := inv
  have im := loaded e st
  have ok : canonical (b+138#64) = true := e.branch 138 (by decide)
  have path := oneStep e (t:=t) 50 (by simpa [offsets] using pc) live im (by simp)
    (by simp [observationAt,permits])
  rw [delta50,pc] at path
  simp [back50] at path
  simp only [Cpu.setRipChecked,ok,ite_true] at path
  have obs : [observationAt t 50] = jump50Trace b := by
    simp [jump50Trace,observationAt,pc]
  rw [obs] at path
  exact ⟨_,path,⟨rfl,live,kept,idx,key,table,stack,hole,cur⟩,rfl⟩

private theorem aux58 (s : Cpu) (a c d f : Val) (h : 2#64 + f = -49#64) :
    effectWith a c d f 58 s = s.setRipChecked (s.rip - 49#64) := by
  simp only [effectWith,fin58,BitVec.add_assoc,h,BitVec.sub_eq_add_neg]

theorem delta58 (s : Cpu) :
    effect 58 s = s.setRipChecked (s.rip - 49#64) :=
  aux58 s (-34#64) (-38#64) (-29#64) (-51#64) (by decide +kernel)

theorem back58 (b : Val) : b + 187#64 - 49#64 = b + 138#64 := by
  rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,show 187#64 + -49#64 = 138#64 by decide +kernel]

def jump58Trace (b : Val) : List Observation := [⟨b+187,2,none,none⟩]

theorem jump58 (e : Boundary r b s q) {h j : Word}
    (inv : Frame (b+187) s q h j t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (jump58Trace b) u ∧ Frame (b+138) s q h j u ∧ u.mem = t.mem := by
  obtain ⟨pc,live,kept,idx,key,table,stack,hole,cur⟩ := inv
  have im := loaded e st
  have ok : canonical (b+138#64) = true := e.branch 138 (by decide)
  have path := oneStep e (t:=t) 58 (by simpa [offsets] using pc) live im (by simp)
    (by simp [observationAt,permits])
  rw [delta58,pc] at path
  simp [back58] at path
  simp only [Cpu.setRipChecked,ok,ite_true] at path
  have obs : [observationAt t 58] = jump58Trace b := by
    simp [jump58Trace,observationAt,pc]
  rw [obs] at path
  exact ⟨_,path,⟨rfl,live,kept,idx,key,table,stack,hole,cur⟩,rfl⟩

end Libp2p.IdxDel.X86_64
