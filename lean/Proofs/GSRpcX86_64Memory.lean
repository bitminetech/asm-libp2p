import Proofs.GSRpcX86_64Segments
import Proofs.GSRpcEdits
import Proofs.GSAllocX86_64Equal

namespace Libp2p.GSRpc.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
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

variable {m n : Mem} {P Q : Val → Prop}

theorem byteStable (h : Stable P m n) {a : Val} (ha : P a) (x : Byte) :
    Stable P m (n.write a x) := fun p out =>
  (Mem.read_write_ne n a p x (fun e => out (e.symm ▸ ha))).trans (h _ out)



theorem widen (h : Stable P m n) (sub : ∀ a, P a → Q a) : Stable Q m n :=
  fun a out => h a (fun hp => out (sub _ hp))


theorem thenWrite {o : Mem} (h : Stable P m n) (g : Stable P n o) : Stable P m o :=
  fun a ha => (g a ha).trans (h a ha)

theorem slotEq (s : Cpu) : slot s = frame s + 8 := by unfold frame slot; bv_omega

abbrev peek := read
abbrev poke := write
theorem unchanged (m : Mem) (P : Word → Prop) : Stable P m m :=
  fun _ _ => rfl

theorem kept {P : Word → Prop} {m n : Mem} (h : Stable P m n) {x : Word}
    (g : ∀ a, AtByte x 8 a → ¬P a) : peek n x = peek m x :=
  h.read (fun a ha => g a (asRegion.mpr ha))

theorem changed {P : Word → Prop} {m n : Mem} (h : Stable P m n) (x v : Word)
    (g : ∀ a, AtByte x 8 a → P a) : Stable P m (poke n x v) :=
  h.word (fun a ha => g a (asRegion.mpr ha))

theorem freshWord {m : Mem} {x y : Word} (v : Word)
    (sep : ∀ a, AtByte x 8 a → ¬AtByte y 8 a) :
    peek (poke m y v) x = peek m x :=
  kept (changed (unchanged m (AtByte y 8)) y v (fun _ h => h)) sep

theorem stackRange {x : Word} {j : Nat} (ok : j+8 ≤ 32)
    (h : AtByte (frame s+word j) 8 x) : localBytes s x :=
  asRegion.mp (subrange j ok h)
theorem requestRange {x : Word} {j : Nat} (ok : j+8 ≤ 40)
    (h : AtByte (s.regs.rsi+word j) 8 x) : requestBytes s x :=
  asRegion.mp (subrange j ok h)
theorem heapRange {x : Word} {j : Nat} (ok : GSAlloc.Slot q.heap j)
    (h : AtByte (s.regs.rdi+word j) 8 x) : stateBytes s q x :=
  asRegion.mp (subrange j ok.2 h)

theorem baseRange {x : Word} (h : AtByte s.regs.rsi 8 x) : requestBytes s x :=
  requestRange (j:=0) (by decide) (by simpa [word,GSAlloc.word] using h)
theorem stackBase {x : Word} (h : AtByte (frame s) 8 x) : localBytes s x :=
  stackRange (j:=0) (by decide) (by simpa [word,GSAlloc.word] using h)

theorem spilled (s : Cpu) : Stable (localBytes s) s.mem (spills s) := by

  unfold spills
  rw [slotEq,BitVec.add_assoc]
  apply changed
  · exact changed (unchanged _ _) _ _ (fun _ h => stackRange (j:=8) (by decide) h)
  exact fun _ h => stackRange (j:=16) (by decide) h

def setupArea (s : Cpu) (x : Word) := localBytes s x ∨ requestBytes s x

theorem preparedOk (b : Word) (s : Cpu) (q : Request) : Stable (setupArea s) s.mem (saved b s q) := by
  have h := widen (spilled s) (Q:=setupArea s) (fun _ z => .inl z)
  have h1 := changed h (s.regs.rsi+32) (body q) (fun _ z => .inr (requestRange (j:=32) (by decide) z))
  have h2 := changed h1 (s.regs.rsi+8) (word (total q)) (fun _ z => .inr (requestRange (j:=8) (by decide) z))
  exact changed h2 (frame s) (b+66) (fun _ z => .inl (stackBase z))

theorem prior (e : Boundary r b s q) {x : Word} (h : ∀ a, AtByte x 8 a → requestBytes s a) :
    peek (spills s) x = peek s.mem x :=
  kept (spilled s) (fun a ha hs => e.unaliased a (.inl hs) (h a ha))

theorem heapInput (e : Boundary r b s q) : GSAlloc.Inputs (peek (saved b s q)) s.regs.rdi (s.regs.rsi+8) q.heap := by
  apply heapInputs e.valid e.fields
  · unfold saved
    rw [freshWord (m:=prepare write s.regs.rsi q (spills s)) (x:=s.regs.rsi+8) (y:=frame s) (b+66)
      (fun a ha hs => e.unaliased a (.inl (stackBase hs)) (requestRange (j:=8) (by decide) ha))]
    simp only [prepare]
    exact readStored (write (spills s) (s.regs.rsi+32) (body q)) (s.regs.rsi+8) (word (total q))
  intro j sj
  refine kept (preparedOk b s q) ?_
  intro a ha
  have st := heapRange sj ha
  exact fun z => z.elim (e.disjoint a st) (e.unaliased a (.inr st))

theorem allocatedOk (e : Boundary r b s q) :
    Stable (owned s q) s.mem (allocated b s q) := by
  have pre := widen (preparedOk b s q) (Q:=owned s q)
    (fun _ h => h.elim Or.inl (fun z => .inr (.inr z)))
  apply afterAlloc e.valid write s.regs.rdi s.regs.rsi (saved b s q) (Stable (owned s q) s.mem)
  · exact changed pre _ _ (fun _ z => .inr (.inr (baseRange z)))
  exact fun _ _ sj _ h => changed h _ _ (fun _ z => .inr (.inl (heapRange sj z)))

theorem receipt (e : Boundary r b s q) : peek (allocated b s q) s.regs.rsi = chunk q := by
  apply afterAlloc e.valid write s.regs.rdi s.regs.rsi (saved b s q) (fun m => peek m s.regs.rsi = chunk q)
  · exact readStored _ _ _
  intro t j sj x h
  exact (freshWord x (fun a ha hs => e.unaliased a (.inr (heapRange sj hs)) (baseRange ha))).trans h

theorem unchangedByAlloc (e : Boundary r b s q) {x : Word}
    (apart : ∀ a, AtByte x 8 a → ¬AtByte s.regs.rsi 8 a ∧ ¬stateBytes s q a) :
    peek (allocated b s q) x = peek (saved b s q) x := by
  apply afterAlloc e.valid write s.regs.rdi s.regs.rsi (saved b s q) (fun m => peek m x = peek (saved b s q) x)
  · exact freshWord _ (fun a h => (apart a h).1)
  intro t j sj v h
  exact (freshWord v (fun a ha hs => (apart a ha).2 (heapRange sj hs))).trans h

theorem payloadOwned (v : Valid q) (nz : chunk q ≠ 0) {i : Nat} (hi : i < (header q).length) :
    stateBytes s q (origin s q+word i) := by
  have h := span v nz
  refine asRegion.mp (⟨⟨(chunk q).toNat + 24 + i,by omega⟩,?_⟩)
  simp [origin,start,word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc]

theorem emitStable {P : Word → Prop} {x : Word} (xs : List Byte) (h : Stable P m n)
    (fits : ∀ i < xs.length, P (x+word i)) : Stable P m (emit Mem.write x n xs) := by
  induction xs generalizing n x with
  | nil => exact h
  | cons z zs ih =>
    apply ih (byteStable h (by simpa [word,GSAlloc.word] using fits 0 (by simp)) z)
    intro i hi
    simpa [word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc] using fits (1 + i) (by simp; omega)

end Libp2p.GSRpc.X86_64
