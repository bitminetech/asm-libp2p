import Proofs.SeenFindX86_64Segments
import Proofs.SeenFindTransport
import Proofs.IdxFindX86_64Equal

namespace Libp2p.SeenFind.X86_64
open X86 hiding Region
open IdxFind (Request DataAt)
open IdxFind.X86_64 (Rights patchOutside)
open VarintPut.X86_64 (Region)

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

theorem asRegion {p a : Val} {n : Nat} : AtByte p n a ↔ Region p n a := by
  constructor
  · rintro ⟨i,h⟩; exact ⟨i.val,i.isLt,h⟩
  · rintro ⟨i,hi,h⟩; exact ⟨⟨i,hi⟩,h⟩

def Stable (P : Val → Prop) (m n : Mem) : Prop :=
  ∀ a, ¬P a → n.read a = m.read a

variable {P : Val → Prop} {m n : Mem}
theorem Stable.word (h : Stable P m n) {p v : Val} (fits : ∀ a, Region p 8 a → P a) :
    Stable P m (n.writeSize .q p v) := by
  intro a ha
  exact (patchOutside _ _ _ _ (fun z => ha (fits a z))).trans (h a ha)

theorem Stable.read (h : Stable P m n) {p : Val} (d : ∀ a, Region p 8 a → ¬P a) :
    n.readSize .q p = m.readSize .q p := by
  apply Mem.readN_congr _ _ _ 8
  exact fun i hi => h _ (d _ ⟨i,hi,rfl⟩)

theorem Stable.data {q : Request} {x y : Val} (h : Stable P m n) (v : IdxFind.Valid q)
    (data : DataAt (m.readSize .q) (fun a => (m.readSize .d a).setWidth 32) m.read x y q)
    (away : ∀ a, Region x q.extent a ∨ Region y 80 a → ¬P a) :
    DataAt (n.readSize .q) (fun a => (n.readSize .d a).setWidth 32) n.read x y q := by
  refine data_transport v data P (by simpa only [asRegion] using away)
    (fun _ d => h.read (by simpa only [asRegion] using d)) ?_ h
  intro a d
  apply congrArg (fun z : Val => z.setWidth 32)
  apply Mem.readN_congr _ _ _ 4
  exact fun i hi => h _ (d _ ⟨⟨i,hi⟩,rfl⟩)

def firstSave (s : Cpu) := s.mem.writeSize .q (frame s + 8) s.regs.rsi
def secondSave (s : Cpu) := (firstSave s).writeSize .q (frame s + 16) s.regs.rdx
def owned (s : Cpu) (a : Val) := Region (frame s) 32 a ∨ Region s.regs.rdx 8 a
def result (b : Val) (s : Cpu) (q : Request) :=
  (spills b s).writeSize .q s.regs.rdx (IdxFind.reference q)

theorem first_stable (s : Cpu) : Stable (Region (frame s) 32) s.mem (firstSave s) := by
  apply Stable.word (fun _ _ => rfl)
  exact fun _ h => asRegion.mp (subrange 8 (by decide : 8+8 ≤ 32) (asRegion.mpr h))

theorem second_stable (s : Cpu) : Stable (Region (frame s) 32) s.mem (secondSave s) :=
  (first_stable s).word (fun _ h => asRegion.mp (subrange 16 (by decide : 16+8 ≤ 32) (asRegion.mpr h)))

theorem saved (b : Val) (s : Cpu) : Stable (Region (frame s) 32) s.mem (spills b s) := by
  apply (second_stable s).word
  rintro _ ⟨i,hi,eq⟩
  exact ⟨i,by omega,eq⟩

theorem intermediate (b : Val) (s : Cpu) (q : Request) :
    Stable (owned s) s.mem (result b s q) :=
  Stable.word (fun a ha => saved b s a (fun x => ha (.inl x))) (fun _ h => .inr h)

theorem finished (b : Val) (s : Cpu) (q : Request) : Stable (owned s) s.mem (expected b s q) :=
  (intermediate b s q).word (fun _ h => .inr h)

variable {r : Rights} {b : Val} {s : Cpu} {q : Request}

theorem loaded (e : Boundary r b s q) (h : Stable (owned s) s.mem n) : ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  apply h
  rintro (stack|out)
  · exact (e.privateStack _ stack).1 ⟨i,List.mem_range.mp hi,rfl⟩
  · exact (e.separate _ out).1 ⟨i,List.mem_range.mp hi,rfl⟩

theorem stack_loaded (e : Boundary r b s q) (h : Stable (Region (frame s) 32) s.mem n) :
    ImageLoaded b n := loaded e (fun a ha => h a (fun x => ha (.inl x)))

theorem readStored (m : Mem) (a v : Val) : (m.writeSize .q a v).readSize .q a = v :=
  readSize_writeSize_q _ _ _

end Libp2p.SeenFind.X86_64
