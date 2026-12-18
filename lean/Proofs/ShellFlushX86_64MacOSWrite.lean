import Models.ShellFlushX86_64MacOSReport
import Proofs.ShellFlushX86_64MacOSDescriptor
namespace Libp2p.ShellFlush.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {τ : Word} {q : ShellConnEvent.Request} {l : ShellDrop.Lease}


open ShellConnEvent

variable {old : Mem}

theorem saved.output (e : Boundary r τ b s q l) (h : saved s m)
    (st : Stable (output s q) m n) : saved s n := by
  apply h.keep st
  rintro x hit ⟨j,lo,hi,inside⟩
  exact e.stackFree _ (protectSlot s j (by omega) x inside) hit

theorem localGood (stable : Stable (temporary τ s) s.mem m) (save : saved s m) : Good τ s q s.mem m :=
  ⟨localOnly stable,stable,save⟩

theorem Good.change (e : Boundary r τ b s q l) (h : Good τ s q old m) (p v : Word)
    (inside : ∀ x, Region p 8 x → output s q x) :
    Good τ s q (store old p v) (store m p v) := by
  have changed : Stable (output s q) m (store m p v) := by
    unfold store
    exact (reflStable (output s q) m).word (v:=v) inside
  exact ⟨thenWrite h.stable (widen changed (fun _ hit => .inr hit)),h.same.word,h.save.output e changed⟩

theorem Good.put (e : Boundary r τ b s q l) (h : Good τ s q old m) (i : Nat) (hi : i+8 ≤ 32) (v : Word) :
    Good τ s q (store old (context s+word i) v) (store m (context s+word i) v) :=
  Good.change e h _ _ (fun _ hit => .inl (slice (by omega : i+8 ≤ 32+used s) hit))

theorem Good.recordWord (e : Boundary r τ b s q l) (h : Good τ s q old m)
    (i : Nat) (hi : i+8 ≤ q.extent) (v : Word) :
    Good τ s q (store old (events s+word i) v) (store m (events s+word i) v) :=
  Good.change e h _ _ (fun _ hit => .inr (slice hi hit))

theorem Good.append (e : Boundary r τ b s q l) (h : Good τ s q old m) {a : Request}
    (valid : Valid a) (fits : Fits a) (extent : a.extent = q.extent) :
    Good τ s q (appendRecord store (events s) a old) (appendRecord store (events s) a m) := by
  have low : 24 ≤ a.cursor := by unfold Request.cursor;have := valid.header;omega
  have hi : a.cursor+32 ≤ q.extent := by unfold Fits Request.room Request.length at fits;omega
  have w0 := Good.recordWord e h 16 (by omega) (word (newCount a))
  have w1 := Good.recordWord e w0 a.cursor (by omega) (record a 0)
  have w2 := Good.recordWord e w1 (a.cursor+8) (by omega) (record a 1)
  have w3 := Good.recordWord e w2 (a.cursor+16) (by omega) (record a 2)
  have w4 := Good.recordWord e w3 (a.cursor+24) (by omega) (record a 3)
  simp only [appendRecord,if_pos fits,dest]
  simpa only [word,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_eq_ofNat] using w4

theorem Good.commit (e : Boundary r τ b s q l) (h : Good τ s q old m) {a : Request}
    (valid : Valid a) (fits : Fits a) (extent : a.extent = q.extent) :
    Good τ s q (ShellDrop.commit store (context s) (events s) a old)
      (ShellDrop.commit store (context s) (events s) a m) := by
  have recorded := Good.append e h valid fits extent
  have first := Good.put e recorded 0 (by decide) (-1)
  have second := Good.put e first 16 (by decide) 0
  have last := Good.put e second 24 (by decide) 0
  simpa [ShellDrop.commit,fits,word] using last

structure Header (s : Cpu) (q : Request) (l : ShellDrop.Lease) (m : Mem) (count : Nat) : Prop where
  extent : m.readSize .q (events s) = word q.extent
  offset : m.readSize .q (events s+8) = word q.offset
  countWord : m.readSize .q (events s+16) = word count
  socket : m.readSize .q (context s) = l.socket
  handle : m.readSize .q (context s+8) = q.handle

theorem headerSize (e : Boundary r τ b s q l) : 24 ≤ q.extent := by
  have := e.valid.header
  have len := e.valid.within
  unfold Request.cursor at len
  omega

variable {count : Nat}

theorem Header.keep (_e : Boundary r τ b s q l) (h : Header s q l m count) {P : Word → Prop} (st : Stable P m n)
    (apart : ∀ p, P p → ¬Region (context s) 16 p ∧ ¬Region (events s) 24 p) :
    Header s q l n count := by
  have c (j : Nat) (hi : j+8 ≤ 16) :
      n.readSize .q (context s+word j) = m.readSize .q (context s+word j) :=
    fixed st (fun _ hit p => (apart _ p).1 (slice hi hit))
  have a (j : Nat) (hi : j+8 ≤ 24) :
      n.readSize .q (events s+word j) = m.readSize .q (events s+word j) :=
    fixed st (fun _ hit p => (apart _ p).2 (slice hi hit))
  have h0 := c 0 (by decide)
  have e0 := a 0 (by decide)
  simp only [show word 0 = 0#64 by rfl,BitVec.add_zero] at h0 e0
  exact ⟨e0.trans h.extent,(a 8 (by decide)).trans h.offset,(a 16 (by decide)).trans h.countWord,
    h0.trans h.socket,(c 8 (by decide)).trans h.handle⟩

theorem Header.temp (e : Boundary r τ b s q l) (h : Header s q l m count) (st : Stable (temporary τ s) m n) :
    Header s q l n count := by
  apply Header.keep e h st
  intro p hit
  constructor
  · intro a
    apply e.stackFree p hit
    left
    apply slice (k:=0) (n:=16) (by omega)
    simpa [word] using a
  · intro a
    apply e.stackFree p hit
    right
    apply slice (k:=0) (n:=24) (by have := headerSize e;omega)
    simpa [word] using a

theorem Header.start (e : Boundary r τ b s q l) (st : Stable (temporary τ s) s.mem n) :
    Header s q l n q.count :=
  Header.temp e ⟨e.extent,e.offset,e.count,e.socket,e.handle⟩ st

end Libp2p.ShellFlush.X86_64.MacOS
