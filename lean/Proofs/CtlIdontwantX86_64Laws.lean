import Proofs.CtlIdontwantStorage
import Proofs.CtlIdontwantX86_64Invariant
import Proofs.CtlIdontwantReference
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.CtlIdontwant.X86_64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}

open SeenFind (AtByte)
def storage (s : Cpu) (q : Request) : Storage Mem :=
  ⟨arg s,ring s,read,write,putByte,Stable (owned s q) s.mem⟩

variable {left head : Word}

theorem byteStable {P : Word → Prop} {m n : Mem} (h : Stable P m n) {p : Word} (inside : P p) (v : Byte) :
    Stable P m (putByte n p v) :=
  fun a ha => (Mem.read_write_ne n p a v (fun eq => ha (eq.symm ▸ inside))).trans (h a ha)

theorem laws (e : Boundary r b s q) : Laws (storage s q) q := by
  have d : Apart (storage s q) q := fun a ha hb =>
    e.distinct _ (asRegion.mp ha) (asRegion.mp hb)
  refine ⟨?_,?_,?_,?_,?_,d.slots⟩
  · intro m a safe ok v
    apply Stable.word safe
    intro x hx
    rcases ok.inside (asRegion.mpr hx) with h|h
    · exact .inl (asRegion.mp h)
    exact .inr (asRegion.mp h)
  · intro m a safe ok v
    exact byteStable safe (.inr (asRegion.mp ok.inside)) v
  · intro m a _ v
    exact readStored m a v
  · intro m a ok v j hj ne
    have delta : Stable (AtByte a 8) m (write m a v) :=
      Stable.word (fun _ _ => rfl) (fun _ h => asRegion.mpr h)
    exact delta.read fun _ h => ok.outside d hj ne (asRegion.mpr h)
  · intro m a ok v j hj
    have delta := byteStable (m:=m) (n:=m) (P:=fun x => x = a) (fun _ _ => rfl) (p:=a) rfl v
    apply delta.read
    rintro _ h rfl
    exact d _ (subrange (8*j) (n:=8) (by omega) (asRegion.mpr h)) ok.inside

theorem initialReady (e : Boundary r b s q) : Ready (storage s q) q s.mem q.budget q.head :=
  ⟨fun _ _ => rfl,by simpa [storage,word] using e.fields.1,
    e.fields.2.1,e.slotsIn,e.budgetIn,e.heartbeatIn,e.headIn⟩

theorem currentData (e : Boundary r b s q) (z : Ready (storage s q) q m left head)
    (j : Nat) (hj : j < q.input.length) :
    m.read (source q (ptr s)+word j) = byteAt q j := by
  have out : ¬owned s q (source q (ptr s)+word j) := by
    intro hx
    apply (e.separate _ hx).2.1
    unfold source word
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact ⟨_,by omega,rfl⟩
  exact (z.safe _ out).trans (e.fields.2.2 _ hj)

theorem reader (e : Boundary r b s q) (z : Ready (storage s q) q m left head) :
    Reader r b {s with mem := m} q := by
  have offset : read m (arg s) = word q.offset := by
    simpa [storage,word] using z.offset
  have safe : Stable (owned s q) s.mem m := z.safe
  exact ⟨e.valid,loaded e safe,e.entry,e.live,e.code,⟨offset,z.size,currentData (s:=s) e z⟩,
    e.targets,e.count,e.body⟩

end Libp2p.CtlIdontwant.X86_64
