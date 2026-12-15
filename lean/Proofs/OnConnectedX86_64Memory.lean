import Proofs.OnConnectedGeometry
import Proofs.PeerEvictX86_64Setup
import Proofs.OnStreamCloseX86_64Ready
import Proofs.OnConnectedX86_64Segments
import Proofs.OnConnectedReference
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.OnConnected.X86_64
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

variable {m n : Mem} {P Q : Val → Prop}

theorem byteStable (h : Stable P m n) {a : Val} (ha : P a) (x : Byte) :
    Stable P m (n.write a x) := fun p out =>
  (Mem.read_write_ne n a p x (fun e => out (e.symm ▸ ha))).trans (h _ out)

theorem bookedStable (s : Cpu) (q : Request) (f : commit q) :
    Stable (owned s q) s.mem (booked s q) := by
  have st0 := (initial s q).word (p:=(record s.regs.rdi q)) (v:=security q) (fun _ x => ⟨f,.inl x⟩)
  have st1 := (st0).word (p:=(record s.regs.rdi q)+8) (v:=updated q) (fun _ x => ⟨f,.inr (.inl x)⟩)
  have st2 := (st1).word (p:=(record s.regs.rdi q)+152) (v:=word (q.used+28)) (fun _ x => ⟨f,.inr (.inr (.inl x))⟩)
  have st3 := (st2).word (p:=(record s.regs.rdi q)+1624) (v:=word (q.used+28)) (fun _ x => ⟨f,.inr (.inr (.inr (.inl x)))⟩)
  unfold booked book write
  exact st3

theorem inside {x : Word} (v : Valid q) (h : owned s q x) : Region s.regs.rdi (extent q) x := by
  apply asRegion.mp
  obtain ⟨f,ranges⟩ := h
  apply subrange (slotOffset q) (fitsState v f.1.1)
  change SeenFind.AtByte (s.regs.rdi+word (slotOffset q)) 1680 x
  rw [← loc]
  have small := f.2
  rcases ranges with header | flag | used | raw | byte
  · simpa using subrange (base:=(record s.regs.rdi q)) 0 (by decide : 0+8 ≤ 1680) (p:=x) (by simpa using (asRegion.mpr header))
  · simpa using subrange (base:=(record s.regs.rdi q)) 8 (by decide : 8+8 ≤ 1680) (p:=x) (by simpa using (asRegion.mpr flag))
  · simpa using subrange (base:=(record s.regs.rdi q)) 152 (by decide : 152+8 ≤ 1680) (p:=x) (by simpa using (asRegion.mpr used))
  · simpa using subrange (base:=(record s.regs.rdi q)) 1624 (by decide : 1624+8 ≤ 1680) (p:=x) (by simpa using (asRegion.mpr raw))
  · unfold fits at small
    have d : dest (record s.regs.rdi q) q = (record s.regs.rdi q) + word (160+q.used) := by simp [dest,word,BitVec.ofNat_add,BitVec.add_assoc]
    rw [d] at byte
    exact subrange (160+q.used) (by omega : 160+q.used+28 ≤ 1680) (asRegion.mpr byte)

theorem copyRead (e : Boundary r b s q) {m : Mem} (h : Stable (owned s q) s.mem m)
    (i : Nat) (hi : i < 28) : m.read (address s.regs.rsi i) = payload q i := by
  refine Eq.trans (h _ ?_) (e.fields.2.2.2.2 i hi)
  intro o
  apply e.buffers _ (inside e.valid o)
  apply asRegion.mp
  exact ⟨⟨i,by omega⟩,rfl⟩

theorem counted (u : Nat) : BitVec.ofNat 64 u + 28 = BitVec.ofNat 64 (u+28) := by
  rw [BitVec.ofNat_add]
  rfl

theorem capacity (v : Valid q) (fl : Flags) :
    Cc.eval .a (Flags.sub .q (word q.used) 740 fl) = decide (¬fits q) := by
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
  t.rip = b+139 ∧ t.ms = none ∧ Kept s t ∧ t.regs.rsp = s.regs.rsp ∧
  t.regs.rsi = s.regs.rsi ∧ t.regs.rdx = word i ∧
  t.regs.rcx = 28 ∧ t.regs.r9 = dest (record s.regs.rdi q) q

end Libp2p.OnConnected.X86_64
