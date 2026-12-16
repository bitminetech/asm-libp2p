import Proofs.GSRpcX86_64Memory
namespace Libp2p.GSRpc.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


open SeenFind (AtByte)

theorem tailWord (e : Boundary r b s q) (j : Nat) (lo : 16 ≤ j) (hi : j+8 ≤ 40) :
    peek (allocated b s q) (s.regs.rsi+word j) =
      peek (poke (spills s) (s.regs.rsi+32) (body q)) (s.regs.rsi+word j) := by
  have req := fun a (h : AtByte (s.regs.rsi+word j) 8 a) => requestRange (s:=s) hi h
  have away : ∀ a, AtByte (s.regs.rsi+word j) 8 a → ¬AtByte s.regs.rsi 8 a ∧ ¬stateBytes s q a := by
    intro a h
    refine ⟨?_,fun st => e.unaliased a (.inr st) (req a h)⟩
    simpa [word,GSAlloc.word] using separateWords hi (j:=0) (by decide) (by omega) h
  rw [unchangedByAlloc e away]
  unfold saved
  refine Eq.trans (freshWord (m:=prepare write s.regs.rsi q (spills s)) (y:=frame s) (b+66)
    (fun a ha hs => e.unaliased a (.inl (stackBase hs)) (req a ha))) ?_
  unfold prepare
  exact freshWord (y:=s.regs.rsi+8) (word (total q)) (fun _ h => separateWords hi (j:=8) (by decide) (by omega) h)

theorem originalWord (e : Boundary r b s q) (j : Nat) (lo : 16 ≤ j) (hi : j+8 ≤ 32) :
    peek (allocated b s q) (s.regs.rsi+word j) = peek s.mem (s.regs.rsi+word j) := by
  rw [tailWord e j lo (by omega)]
  exact (freshWord (m:=spills s) (y:=s.regs.rsi+32) (body q) (fun _ h =>
    separateWords (by omega) (j:=32) (by decide) (by omega) h)).trans
    (prior e (fun _ h => requestRange (j:=j) (by omega) h))

theorem bodyRead (e : Boundary r b s q) : peek (allocated b s q) (s.regs.rsi+32) = body q :=
  (tailWord e 32 (by decide) (by decide)).trans (readStored _ _ _)

theorem pieces (e : Boundary r b s q) {m : Mem} (h : Stable (stateBytes s q) (allocated b s q) m) :
    peek m (s.regs.rsi+24) = q.field ∧ peek m (s.regs.rsi+16) = q.length := by
  have atWord (j : Nat) (lo : 16 ≤ j) (hi : j+8 ≤ 32) :
      peek m (s.regs.rsi+word j) = peek s.mem (s.regs.rsi+word j) := by
    refine (kept h ?_).trans (originalWord e j lo hi)
    exact fun a ha st => e.unaliased a (.inr st) (requestRange (j:=j) (by omega) ha)
  exact ⟨(atWord 24 (by decide) (by decide)).trans e.fields.field,
    (atWord 16 (by decide) (by decide)).trans e.fields.length⟩

theorem localLoad (e : Boundary r b s q) {x : Word} (here : ∀ a, AtByte x 8 a → localBytes s a)
    (apart : ∀ a, AtByte x 8 a → ¬AtByte (frame s) 8 a)
    : peek (allocated b s q) x = peek (spills s) x := by
  have away (a : Word) (h : AtByte x 8 a) := e.unaliased a (.inl (here a h))
  rw [unchangedByAlloc e (x:=x) (fun a ha =>
    ⟨fun z => away a ha (baseRange z),fun z => e.disjoint a z (here a ha)⟩)]
  unfold saved
  refine Eq.trans (freshWord (m:=prepare write s.regs.rsi q (spills s)) (y:=frame s) (b+66) apart) ?_
  unfold prepare
  refine Eq.trans (freshWord (y:=s.regs.rsi+8) (word (total q))
    (fun a ha h => away a ha (requestRange (j:=8) (by decide) h))) ?_
  exact freshWord (y:=s.regs.rsi+32) (body q)
    (fun a ha h => away a ha (requestRange (j:=32) (by decide) h))

theorem pointers (e : Boundary r b s q) :
    peek (allocated b s q) (slot s) = s.regs.rdi ∧ peek (allocated b s q) (slot s+8) = s.regs.rsi := by

  have loc (j : Nat) (h : 8 ≤ j) (hj : j+8 ≤ 32) :
      peek (allocated b s q) (frame s+word j) = peek (spills s) (frame s+word j) := by
    apply localLoad e (fun _ z => stackRange hj z)
    intro a ha
    simpa [word,GSAlloc.word] using separateWords (i:=j) (j:=0) (by omega) (by decide) (by omega) ha
  rw [slotEq,BitVec.add_assoc]
  change peek (allocated b s q) (frame s+word 8) = _ ∧ peek (allocated b s q) (frame s+word 16) = _
  rw [loc 8 (by decide) (by decide),loc 16 (by decide) (by decide)]
  unfold spills
  rw [slotEq,BitVec.add_assoc]
  refine ⟨?_,readStored _ _ _⟩
  exact (freshWord (m:=write s.mem (frame s+8) s.regs.rdi) (y:=frame s+word 16) s.regs.rsi
    (fun _ z => separateWords (p:=frame s) (i:=8) (j:=16) (by decide) (by decide) (by decide) z)).trans
    (readStored _ _ _)

end Libp2p.GSRpc.X86_64
