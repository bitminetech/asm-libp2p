import Proofs.PeerEvictX86_64Setup
import Proofs.OnStreamCloseX86_64Ready
import Proofs.PBBytesX86_64Segments
import Proofs.PBBytesSpan
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.PBBytes.X86_64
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


theorem testSmall (x : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q x 128 f) = decide (x.toNat < 128) := by
  have h := OnStreamClose.X86_64.aeFlag f x 128
  simp [Cc.eval,BitVec.lt_def] at h ⊢
  exact h

def Held (s t : Cpu) (q : Request) (pc a d v : Word) :=
  t.rip = pc ∧ t.ms = none ∧ Kept s t ∧ t.regs.rsp = s.regs.rsp ∧
  t.regs.rdi = ptr s ∧ t.regs.rsi = a ∧ t.regs.rdx = dest (input s) q ∧ t.regs.rcx = out s ∧
  t.regs.r8 = d ∧ t.regs.rax = v

def Writable (r : Rights) (s : Cpu) (q : Request) (a : Word) :=
  owned s q a ∧ r.write a 1
def Readable (r : Rights) (s : Cpu) (q : Request) (a : Word) :=
  ¬owned s q a ∧ r.read a 1

theorem writable (e : Boundary r b s q) :
    Span (Writable r s q) (dest (input s) q) q.total :=
  fun i hi => ⟨.inl ⟨i,hi,rfl⟩,e.frameW i hi⟩

theorem readable (e : Boundary r b s q) :
    Span (Readable r s q) (source (arg s) q) q.count :=
  fun i hi => ⟨e.borrowed i hi,e.frameR i hi⟩

theorem sizeValue (e : Boundary r b s q) (h : Stable (owned s q) s.mem n) :
    n.readSize .q (ptr s + 8) = q.value := by
  refine Eq.trans (h.read ?_) e.fields.2.1
  rintro a ⟨i,hi,rfl⟩
  simpa [address,word,BitVec.ofNat_add,BitVec.add_assoc] using e.request (8 + i) (by omega)

end Libp2p.PBBytes.X86_64
