import Proofs.CtlIdontwantStorage
import Proofs.CtlIdontwantARM64Invariant
import Proofs.CtlIdontwantReference
import Proofs.PeerEvictARM64Memory
namespace Libp2p.CtlIdontwant.ARM64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


open SeenFind (AtByte)
def storage (s : State) (q : Request) : Storage Memory :=
  ⟨arg s,ring s,Memory.read64,write,putByte,Stable (owned s q) s.mem⟩

variable {left head : Word}

theorem byteStable {P : Word → Prop} (h : Stable P m n) {p : Word} (inside : P p) (v : Byte) :
    Stable P m (putByte n p v) := by
  exact ⟨fun a => (write8_perm _ _ _ _).trans (h.1 a),
    fun a k ha => PeerEvict.ARM64.writeByteReadable _ _ _ (h.2.1 a k ha),
    fun a k => by simp only [putByte,Memory.canWrite, write8_allPerm]; exact h.2.2.1 a k,
    fun a ha => (PeerEvict.ARM64.cellByteWrite n p a v (fun eq => ha (eq.symm ▸ inside))).trans
      (h.2.2.2 a ha)⟩

theorem laws (e : CallBoundary b s q) : Laws (storage s q) q := by
  have d : Apart (storage s q) q := e.distinct
  refine ⟨?_,?_,?_,?_,?_,d.slots⟩
  · intro m a safe ok v
    exact Stable.word safe fun _ h => ok.inside h
  · intro m a safe ok v
    exact byteStable safe (.inr ok.inside) v
  · intro m a _ v
    exact readWordWrite m a v
  · intro m a ok v j hj ne
    have delta := (Stable.refl (AtByte a 8) m).word (p:=a) (v:=v) (fun _ h => h)
    exact delta.read64 fun k hk => ok.outside d hj ne ⟨⟨k,hk⟩,rfl⟩
  · intro m a ok v j hj
    have delta := byteStable (Stable.refl (fun p => p = a) m) (p:=a) rfl v
    apply delta.read64
    intro k hk eq
    have inH : AtByte (arg s+word (8*j)) 8 a := ⟨⟨k,hk⟩,eq.symm⟩
    exact d _ (subrange (8*j) (n:=8) (by omega) inH) ok.inside

theorem initialReady (e : CallBoundary b s q) : Ready (storage s q) q s.mem q.budget q.head :=
  ⟨Stable.refl _ _,by simpa [storage,word] using e.fields.1,
    e.fields.2.1,e.slotsIn,e.budgetIn,e.heartbeatIn,e.headIn⟩

theorem currentData (e : CallBoundary b s q) (z : Ready (storage s q) q m left head)
    (j : Nat) (hj : j < q.input.length) :
    m.read8 (source q (ptr s)+word j) = byteAt q j := by
  have out : ¬owned s q (source q (ptr s)+word j) := by
    intro hx
    apply (e.separate _ hx).2.1
    unfold source word
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact ⟨⟨_,by omega⟩,rfl⟩
  exact (Stable.read8 z.safe _ out).trans (e.fields.2.2 _ hj)

theorem reader (e : CallBoundary b s q) (z : Ready (storage s q) q m left head) :
    Reader b {s with mem := m} q := by
  have offset : m.read64 (arg s) = word q.offset := by
    simpa [storage,word] using z.offset
  have safe : Stable (owned s q) s.mem m := z.safe
  exact ⟨loaded e safe,e.start,e.running,e.valid,⟨offset,z.size,currentData (s:=s) e z⟩,
    safe.2.1 _ _ e.count,fun j h => safe.2.1 _ _ (e.body j h)⟩

end Libp2p.CtlIdontwant.ARM64
