import Proofs.GSSendPartialX86_64Reserve
namespace Libp2p.GSSendPartial.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




theorem stackAway (e : Boundary r b s q) (j : Nat) (ok : j+8 ≤ 32) {x : Word}
    (h : AtByte (frame s+word j) 8 x) : ¬work s q x := by
  have loc := stackRange (s:=s) ok h
  rintro (z|z|z)
  · exact (e.inner x z).1 loc
  · exact e.disjoint x z loc
  apply e.unaliased _ (.inl loc)
  obtain ⟨i,hi,rfl⟩ := z; exact ⟨i,by omega,rfl⟩

theorem savedWork (s : Cpu) (q : Request) : Stable (requestBytes s) (spills s) (saved s q) := by
  unfold saved prepare
  apply changed
  · apply changed
    · exact unchanged _ _
    exact fun _ h => requestRange (j:=16) (by decide) h
  exact fun _ h => requestRange (j:=24) (by decide) h

theorem stackRead (e : Boundary r b s q) (h : Reserved b s q) (j : Nat) (ok : j+8 ≤ 32) (low : 8 ≤ j) :
    peek (allocated b s q) (frame s+word j) = peek (spills s) (frame s+word j) := by
  refine (kept h.stable (fun _ z => stackAway e j ok z)).trans ?_
  refine (freshWord (m:=saved s q) (x:=frame s+word j) (y:=frame s) (b+85) ?_).trans
    (kept (savedWork s q) (fun x z => e.unaliased x (.inl (stackRange ok z))))
  intro x hx hz
  exact apart (p:=frame s) (i:=j) (j:=0) (by omega) (by decide) (by omega) hx
    (by simpa [word,GSRpc.word,GSAlloc.word] using hz)

theorem pointers (e : Boundary r b s q) (h : Reserved b s q) :
    peek (allocated b s q) (slot s) = s.regs.rdi ∧ peek (allocated b s q) (slot s+8) = s.regs.rsi := by
  have lo := stackRead e h 8 (by decide) (by decide)
  have hi := stackRead e h 16 (by decide) (by decide)
  rw [show frame s + word 8 = slot s from (slotEq s).symm] at lo
  rw [show frame s + word 16 = slot s+8 by rw [slotEq,BitVec.add_assoc];rfl] at hi
  rw [lo,hi,spills]
  constructor
  case right =>
    refine (freshWord (x:=slot s+8) (y:=slot s+16) (eventPtr s) ?_).trans (readStored _ _ _)
    exact fun _ h => apart (p:=slot s) (i:=8) (j:=16) (by decide) (by decide) (by decide) h
  refine (freshWord (x:=slot s) (y:=slot s+16) (eventPtr s) ?_).trans ?_
  · intro x hx
    apply apart (p:=slot s) (i:=0) (j:=16) (by decide) (by decide) (by decide)
    simpa [word,GSRpc.word,GSAlloc.word] using hx
  refine Eq.trans (freshWord (m:=write s.mem (slot s) s.regs.rdi) (x:=slot s)
    (y:=slot s+8) s.regs.rsi ?_) (readStored _ _ _)
  intro x hx
  apply apart (p:=slot s) (i:=0) (j:=8) (by decide) (by decide) (by decide)
  simpa [word,GSRpc.word,GSAlloc.word] using hx

theorem eventSaved (e : Boundary r b s q) (h : Reserved b s q) :
    peek (allocated b s q) (slot s+16) = eventPtr s := by
  have rd := stackRead e h 24 (by decide) (by decide)
  rw [show frame s + word 24 = slot s+16 by rw [slotEq,BitVec.add_assoc];rfl] at rd
  rw [rd,spills]
  exact readStored _ _ _

end Libp2p.GSSendPartial.X86_64
