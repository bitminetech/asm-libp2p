import Proofs.ScoreDeliveryX86_64Found
import Proofs.ScoreDeliveryX86_64Min
namespace Libp2p.ScoreDelivery.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


open BehaviourPenalty.X86_64 (Masked stickyBits)

theorem baseStable (P : Val → Prop) (m : Mem) : Stable P m m := fun _ _ => rfl

theorem widen {P Q : Val → Prop} {m n : Mem} (h : Stable P m n) (sub : ∀ a, P a → Q a) :
    Stable Q m n := fun a no => h a (fun inside => no (sub _ inside))

theorem loaded {n : Mem} (e : Boundary r b s q) (h : Stable (owned s q) s.mem n) : ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩

def firstMem (s : Cpu) (q : Request) := firstStep .x86_64 write (s.regs.rdi) q s.mem
def firstFlags (s : Cpu) (q : Request) := if q.first = 0 then s.mxcsr else
  accrue .x86_64 raiseBits s.mxcsr q.firstCount q.firstCap

theorem firstFrame (q : Request) (s : Cpu) :
    Stable (fun a => q.first ≠ 0 ∧ Region (cell (s.regs.rdi) q+24) 8 a) s.mem (firstMem s q) := by
  unfold firstMem firstStep
  split
  · exact baseStable _ _
  rename_i h
  exact (baseStable _ _).word (fun _ ha => ⟨h,ha⟩)

theorem firstOwned (s : Cpu) (h : active q) : Stable (owned s q) s.mem (firstMem s q) :=
  widen (firstFrame q s) (fun _ ha => ⟨h,.inl ha⟩)

theorem preserved (s : Cpu) (q : Request) : Stable (owned s q) s.mem (result s q) := by
  unfold result reference
  split
  · rename_i h
    have frame := firstOwned s h
    unfold meshStep
    split
    · rename_i mesh
      exact frame.word (fun _ ha => ⟨h,.inr ⟨mesh,ha⟩⟩)
    exact frame
  exact baseStable _ _

theorem meshFields (e : Boundary r b s q) :
    (firstMem s q).readSize .q (cell (s.regs.rdi) q) = q.membership ∧
    (firstMem s q).readSize .q (cell (s.regs.rdi) q+32) = q.meshCount ∧
    (firstMem s q).readSize .q (topicSlot (s.regs.rdi) q+400) = q.meshCap := by
  obtain ⟨_,_,_,_,_,_,_,_,_,member,_,_,count,cap⟩ := e.fields
  have h := firstFrame q s
  exact ⟨(h.read (fun _ hi hit => (e.apart _ hit.2).1 hi)).trans member,
    (h.read (fun _ hi hit => (e.apart _ hit.2).2.1 hi)).trans count,
    (h.read (fun _ hi hit => (e.apart _ hit.2).2.2 hi)).trans cap⟩


def Good (f : BitVec 32) := (f >>> 7) &&& 0x3f#32 = 0x3f#32 ∧ mxcsrRC f = 0
theorem Good.raise {f : BitVec 32} (h : Good f) (x : Exceptions) : Good (raiseBits f x) := by
  rw [Good,raiseBits,(control f x).1,(control f x).2]
  exact h

theorem firstGood (e : Boundary r b s q) : Good (firstFlags s q) := by
  have start : Good s.mxcsr := ⟨e.masked,e.rounding⟩
  unfold firstFlags
  split
  · exact start
  exact (start.raise _).raise _

def AtSite (s t : Cpu) (q : Request) (pc : Val) (m : Mem) (f : BitVec 32) :=
  t.rip = pc ∧ t.ms = none ∧ t.mem = m ∧ t.mxcsr = f ∧
  t.regs.rdi = cell s.regs.rdi q ∧ t.regs.rcx = topicSlot s.regs.rdi q ∧
  t.regs.rsp = s.regs.rsp ∧ t.xmm.get .x2 = (0x3ff0000000000000#64).setWidth 128 ∧
  saved t = saved s

theorem savedEq {s t : Cpu} (k : Kept s t) : saved t = saved s := by
  obtain ⟨a,b,c,d,e,f,g,h,i,_,j⟩ := k
  simp [saved,a,b,c,d,e,f,g,h,i,j]

@[simp] theorem saveZero (x : Xmms) (v : BitVec 128) :
    ((((x.set .x0 v).set .x0 0#128).set .x2 0#128).set .x3 0#128) = (((x.set .x0 0#128).set .x2 0#128).set .x3 0#128) := rfl
@[simp] theorem saveTwo (x : Xmms) (v : BitVec 128) :
    ((((x.set .x2 v).set .x0 0#128).set .x2 0#128).set .x3 0#128) = (((x.set .x0 0#128).set .x2 0#128).set .x3 0#128) := rfl
@[simp] theorem saveThree (x : Xmms) (v : BitVec 128) :
    ((((x.set .x3 v).set .x0 0#128).set .x2 0#128).set .x3 0#128) = (((x.set .x0 0#128).set .x2 0#128).set .x3 0#128) := rfl

end Libp2p.ScoreDelivery.X86_64
