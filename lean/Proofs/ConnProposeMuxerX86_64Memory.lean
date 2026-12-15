import Proofs.PeerEvictX86_64Setup
import Proofs.OnStreamCloseX86_64Ready
import Proofs.ConnProposeMuxerX86_64Segments
import Proofs.ConnProposeMuxerReference
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.ConnProposeMuxer.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem loaded {n : Mem} (e : Boundary r b s q) (h : Stable (owned s q) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩



theorem initial (s : Cpu) (q : Request) : Stable (owned s q) s.mem s.mem :=
  fun _ _ => rfl

theorem flagged {t : Mem} (h : Stable (owned s q) s.mem t) :
    Stable (owned s q) s.mem (write t (s.regs.rdi+8) (updated q)) :=
  h.word (fun _ x => .inl x)

variable {m n : Mem} {P Q : Val → Prop}

theorem byteStable (h : Stable P m n) {a : Val} (ha : P a) (x : Byte) :
    Stable P m (n.write a x) := fun p out =>
  (Mem.read_write_ne n a p x (fun e => out (e.symm ▸ ha))).trans (h _ out)

theorem bookedStable (s : Cpu) (q : Request) :
    Stable (owned s q) s.mem (booked s q) :=
  by
    unfold booked book write
    exact (flagged (initial s q)).word (p:=s.regs.rdi+152) (v:=word (q.used+34)) (fun _ x => .inr (.inl x))

theorem inside {x : Word} (h : owned s q x) : Region s.regs.rdi 1680 x := by
  apply asRegion.mp
  rcases h with flag | used | ⟨f,byte⟩
  · exact subrange 8 (by decide : 8+8 ≤ 1680) (asRegion.mpr flag)
  · exact subrange 152 (by decide : 152+8 ≤ 1680) (asRegion.mpr used)
  · unfold fits at f
    have d : dest s.regs.rdi q = s.regs.rdi + word (160+q.used) := by simp [dest,word,BitVec.ofNat_add,BitVec.add_assoc]
    rw [d] at byte
    exact subrange (160+q.used) (by omega : 160+q.used+34 ≤ 1680) (asRegion.mpr byte)

theorem copyRead (e : Boundary r b s q) {m : Mem} (h : Stable (owned s q) s.mem m)
    (i : Nat) (hi : i < 34) : m.read (address (source s.regs.rsi q) i) = payload q i := by
  refine Eq.trans (h _ ?_) (readTable q e.fields.2.2.2 i hi)
  intro o
  apply e.buffers _ (inside o)
  apply asRegion.mp
  unfold source
  split
  · exact subrange 40 (by decide : 40+34 ≤ 80) ⟨⟨i,hi⟩,rfl⟩
  · exact ⟨⟨i,by omega⟩,rfl⟩

theorem counted (u : Nat) : BitVec.ofNat 64 u + 34 = BitVec.ofNat 64 (u+34) := by
  rw [BitVec.ofNat_add]
  rfl


theorem capacity (v : Valid q) (fl : Flags) :
    Cc.eval .a (Flags.sub .q (word q.used) 734 fl) = decide (¬fits q) := by
  rw [PeerEvict.X86_64.above]
  have hv := v.capacity
  simp [fits,word,Nat.mod_eq_of_lt (show q.used < 2^64 by omega)]

theorem logicTest (f : Flags) (af : Bool) (a : Val) :
    Cc.eval .ne (Flags.logic .d (a &&& 1) af f) = !decide (a &&& 1 = 0) := by
  have trunc : Value.trunc .d (a &&& 1) = a &&& 1 := by
    simp [Value.trunc,Size.mask,BitVec.and_assoc]
  simp only [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_false_iff_not]

def Cursor (b : Word) (s t : Cpu) (q : Request) (i : Nat) :=
  t.rip = b+83 ∧ t.ms = none ∧ Kept s t ∧ t.regs.rsp = s.regs.rsp ∧
  t.regs.rsi = source s.regs.rsi q ∧ t.regs.rdx = word i ∧
  t.regs.rcx = 34 ∧ t.regs.r9 = dest s.regs.rdi q

end Libp2p.ConnProposeMuxer.X86_64
