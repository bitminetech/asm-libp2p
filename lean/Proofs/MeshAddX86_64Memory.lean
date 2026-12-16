import Proofs.MeshAddX86_64Segments
import Proofs.GSSendGraftX86_64Equal
import Proofs.HeapFreeX86_64Memory
namespace Libp2p.MeshAdd.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




variable {m n : Mem}

theorem loaded {n : Mem} (e : Boundary r b s q) (h : Stable (owned s q) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩

variable {P Q : Val → Prop}

theorem widen (h : Stable P m n) (sub : ∀ a, P a → Q a) : Stable Q m n :=
  fun a out => h a (fun hp => out (sub _ hp))


theorem thenWrite {o : Mem} (h : Stable P m n) (g : Stable P n o) : Stable P m o :=
  fun a ha => (g a ha).trans (h a ha)

abbrev peek := read
abbrev poke := write
theorem unchanged (m : Mem) (P : Word → Prop) : Stable P m m :=
  fun _ _ => rfl

theorem kept {P : Word → Prop} {m n : Mem} (h : Stable P m n) {x : Word}
    (g : ∀ a, AtByte x 8 a → ¬P a) : peek n x = peek m x :=
  h.read (fun a ha => g a (asRegion.mpr ha))

theorem changed {P : Word → Prop} {m n : Mem} (h : Stable P m n) (x v : Word)
    (g : ∀ a, AtByte x 8 a → P a) : Stable P m (poke n x v) :=
  h.word (fun a ha => g a (asRegion.mpr ha))

def AtPC (s t : Cpu) (loc stack : Word) (m : Mem) :=
  t.rip = loc ∧ t.ms = none ∧ Kept s t ∧ t.regs.rsp = stack ∧ t.mem = m

theorem edit (e : Boundary r b s q) (h : Stable (owned s q) s.mem m)
    {a : Word} (ok : changes s q a) (v : Word) :
    Stable (owned s q) s.mem (write m a v) :=
  h.word (fun x hx => .inr (.inl (.inr (e.data a (.inr ok) x hx))))
theorem savedJoin (e : Boundary r b s q) : Stable (owned s q) s.mem (save b s (joined s q)) := by
  have d := unchanged s.mem (owned s q)
  have c0 : changes s q (cell s.regs.rdi q) := .inl rfl
  have d := edit e d c0 (q.membership ||| 2)
  have c1 : changes s q (cell s.regs.rdi q+8) := .inr (.inl rfl)
  have d := edit e d c1 (q.now)
  have c2 : changes s q (topicSlot s.regs.rdi q+288) := .inr (.inr (.inl rfl))
  have d := edit e d c2 (q.mesh+1)
  have c3 : changes s q (s.regs.rsi+40) := .inr (.inr (.inr (.inl rfl)))
  have d := edit e d c3 (peerOffset q)
  have c4 : changes s q (s.regs.rsi+48) := .inr (.inr (.inr (.inr (rfl))))
  have d := edit e d c4 (topicOffset q)
  unfold save joined joinMesh
  exact d.word (p:=frame s) (v:=b+122) (fun _ => Or.inl)

end Libp2p.MeshAdd.X86_64
