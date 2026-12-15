import Proofs.HeapFreeX86_64Segments
import Proofs.HeapFreeWords
import Proofs.PeerEvictX86_64Setup

namespace Libp2p.HeapFree.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open PeerEvict.X86_64 (Stable carry zeroCompare)
open VarintPut.X86_64 (Observation Region)
open McSent.X86_64 (shiftLeft shiftFromCL)
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request} {k : Block} {m n : Mem}


abbrev Intact (s : Cpu) (q : Request) (m : Mem) := Stable (owned s q) s.mem m

theorem loaded (e : Boundary r b s q) (h : Intact s q n) : ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩


theorem storeSlot (h : Intact s q m) {i : Nat} (si : Slot q i) (x : Word) :
    Intact s q (m.writeSize .q (s.regs.rdi+word i) x) :=
  h.word (fun _ a => ⟨i,si,a⟩)

theorem law (v : Valid q) (base : Word) : SeparateWords q base read write := by
  intro m i j x si sj ne
  have stable : Stable (Region (base+word i) 8) m (write m (base+word i) x) :=
    Stable.word (m := m) (n := m) (fun _ _ => rfl) (fun _ a => a)
  apply stable.read
  rintro _ ⟨y,hy,rfl⟩ ⟨z,hz,eq⟩
  exact apartWords v si sj ne base hz hy eq.symm

structure Ready (b : Val) (s t : Cpu) (q : Request) (pc : Nat) : Prop where
  live : t.ms = none
  pc : t.rip = b + word pc
  held : Kept s t
  stack : t.regs.rsp = s.regs.rsp
  intact : Intact s q t.mem

structure Loop (b : Val) (s t : Cpu) (q : Request) (k : Block) (pc : Nat) : Prop
    extends Ready b s t q pc where
  heap : t.regs.rsi = s.regs.rdi + word q.start
  pos : t.regs.rdx = word k.pos
  size : t.regs.r10 = word k.size
  cap : t.regs.rdi = word q.capacity
  list : t.regs.r8 = s.regs.rdi + word (head k.order)
  tag : t.regs.r9 = freeTag k.order

def Checked (r : Rights) (b : Val) (s : Cpu) (q : Request) (t : Cpu) (es : List Observation) (u : Cpu) :=
  Segment r b t es u ∧ Safe s q es

theorem Checked.append {es fs : List Observation} {w : Cpu}
    (a : Checked r b s q t es u) (c : Checked r b s q u fs w) :
    Checked r b s q t (es ++ fs) w := by
  refine ⟨a.1.append c.1,?_⟩
  intro o ho
  exact (List.mem_append.mp ho).elim (a.2 _) (c.2 _)

theorem check {es : List Observation} {xs : List (Fin 51)}
    (e : Boundary r b s q) (loc : Located b t xs) (val : trace t xs = es)
    (safe : Safe s q es) : Checked r b s q t es (roll t xs) := by
  refine ⟨?_,safe⟩
  rw [←val]
  apply loc.run e.code
  rw [val]
  intro o ho
  obtain ⟨rd,wr⟩ := safe o ho
  constructor
  · intro a n eq
    obtain ⟨rfl,h⟩ := rd _ _ eq
    rcases h with rfl|rfl|⟨i,si,rfl⟩
    · exact e.input
    · exact e.readReturn
    exact (e.grants _ si).1
  intro a n eq
  obtain ⟨rfl,i,si,rfl⟩ := wr _ _ eq
  exact (e.grants _ si).2

theorem different (a b : Val) (f : Flags) :
    Cc.eval .ne (Flags.sub .q a b f) = decide (a ≠ b) := by
  change (! Cc.eval .e (Flags.sub .q a b f)) = _
  rw [zeroCompare]
  simp

theorem zeroTest (a : Val) (af : Bool) (f : Flags) :
    Cc.eval .e (Flags.logic .q a af f) = decide (a = 0#64) := by
  simp only [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,ShellSize.X86_64.trunc_quad]
  exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq,decide_eq_true_eq]; rfl)

theorem plus (a : Word) (i j : Nat) : a + word i + word j = a + word (i+j) := by
  unfold word
  rw [BitVec.ofNat_add,BitVec.add_assoc]

theorem tagOrder (v : Valid q) (h : k.InHeap q) :
    Value.trunc .d (freeTag k.order &&& 4294967295#64) = word k.order := by
  have : k.order ≤ 40 := Nat.le_trans h.2.1 v.upper
  simp [Value.trunc,Size.mask]
  apply BitVec.eq_of_toNat_eq
  simp only [freeTag,flag,BitVec.toNat_and,BitVec.toNat_add,exactWord (show k.order < 2^64 by omega)]
  change ((4294967296 + k.order) % 2^64) &&& (2^32-1) &&& (2^32-1) = k.order
  simp only [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem upTag (k : Block) : freeTag k.order + 1#64 = freeTag k.parent.order := by
  unfold freeTag
  rw [BitVec.add_assoc]
  exact congrArg (flag + ·) (BitVec.ofNat_add ..).symm

theorem buddyWord (k : Block) : word k.pos ^^^ word k.size = word k.buddy :=
  (BitVec.ofNat_xor).symm

end Libp2p.HeapFree.X86_64
