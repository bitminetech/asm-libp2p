import Proofs.GSSendExtX86_64Segments
import Proofs.GSSendExtWords
import Proofs.GSRpcX86_64Equal
import Proofs.GSPushX86_64Equal

namespace Libp2p.GSSendExt.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem loaded {n : Mem} (e : Boundary r b s q) (h : Stable (owned s q) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ (.inl hz)).1 ⟨i,List.mem_range.mp hi,rfl⟩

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
theorem requestRange {x : Word} {j : Nat} (ok : j+8 ≤ 48)
    (h : AtByte (s.regs.rsi+word j) 8 x) : requestBytes s x :=
  asRegion.mp (subrange j ok h)
theorem heapRange {x : Word} {j : Nat} (ok : GSAlloc.Slot q.heap j)
    (h : AtByte (s.regs.rdi+word j) 8 x) : stateBytes s q x :=
  asRegion.mp (subrange j ok.2 h)

theorem baseRange {x : Word} (h : AtByte s.regs.rsi 8 x) : requestBytes s x :=
  requestRange (j:=0) (by decide) (by simpa [word,GSRpc.word,GSAlloc.word] using h)
theorem stackBase {x : Word} (h : AtByte (frame s) 8 x) : localBytes s x :=
  stackRange (j:=0) (by decide) (by simpa [word,GSRpc.word,GSAlloc.word] using h)

theorem spilled (s : Cpu) : Stable (localBytes s) s.mem (spills s) := by

  unfold spills
  rw [slotEq,BitVec.add_assoc]
  apply changed
  · exact changed (unchanged _ _) _ _ (fun _ h => stackRange (j:=8) (by decide) h)
  exact fun _ h => stackRange (j:=16) (by decide) h

def setupArea (s : Cpu) (x : Word) := localBytes s x ∨ requestBytes s x


theorem flag (e : Boundary r b s q) : peek (spills s) (s.regs.rdi+1216) = q.enabled :=
  (kept (spilled s) (fun _ z => e.disjoint _ (heapRange (flagSlot e.valid) z))).trans e.fields.enabled

theorem firstStore (s : Cpu) : Stable (setupArea s) s.mem (poke (spills s) (s.regs.rsi+16) 4) :=
  changed (widen (spilled s) (fun _ z => .inl z)) _ _
    (fun _ z => .inr (requestRange (j:=16) (by decide) z))

theorem preparedOk (s : Cpu) : Stable (setupArea s) s.mem (saved s) := by
  unfold saved prepare
  rw [four]
  exact changed (firstStore s) _ _ (fun _ z => .inr (requestRange (j:=24) (by decide) z))

theorem submittedOk (b : Word) (s : Cpu) : Stable (setupArea s) s.mem (submitted b s) :=
  changed (preparedOk s) _ _ (fun _ z => .inl (stackBase z))

theorem inside (s : Cpu) (q : Request) (x : Word) (h : setupArea s x) : owned s q x :=
  h.imp_right Or.inr

theorem argsRead (e : Boundary r b s q) (j : Nat) (ok : j+8 ≤ 48) :
    peek (submitted b s) (s.regs.rsi+word j) = peek (saved s) (s.regs.rsi+word j) :=
  freshWord (m:=saved s) (y:=frame s) (b+48) (fun x h hs => e.unaliased x (.inl (stackBase hs)) (requestRange ok h))

theorem input (e : Boundary r b s q) : GSRpc.Inputs (peek (submitted b s)) s.regs.rdi s.regs.rsi (rpc q) := by
  apply rpcInputs e.valid e.fields
  · refine (argsRead e 16 (by decide)).trans ?_
    unfold saved prepare
    rw [four]
    refine Eq.trans (freshWord (m:=poke (spills s) (s.regs.rsi+16) 4) (x:=s.regs.rsi+16) (y:=s.regs.rsi+24) 3 ?_) (readStored (spills s) (s.regs.rsi+16) 4)
    exact fun _ h => GSRpc.separateWords (p:=s.regs.rsi) (i:=16) (j:=24) (by decide) (by decide) (by decide) h
  · refine (argsRead e 24 (by decide)).trans ?_
    unfold saved prepare peek read write
    exact readStored _ _ _
  intro j sj
  refine kept (submittedOk b s) ?_
  intro a ha
  have st := heapRange sj ha
  exact fun z => z.elim (e.disjoint a st) (e.unaliased a (.inr st))

theorem held (e : Boundary r b s q) : peek (submitted b s) (s.regs.rsi+40) = word q.push.peer := by
  refine (argsRead e 40 (by decide)).trans ?_
  unfold saved prepare
  refine (freshWord (m:=poke (spills s) (s.regs.rsi+16) (word payload.length)) (x:=s.regs.rsi+40) (y:=s.regs.rsi+24) 3 ?_).trans ((freshWord (m:=spills s) (x:=s.regs.rsi+40) (y:=s.regs.rsi+16) (word payload.length) ?_).trans ?_)
  · exact fun _ h => apart (p:=s.regs.rsi) (i:=40) (j:=24) (by decide) (by decide) (by decide) h
  · exact fun _ h => apart (p:=s.regs.rsi) (i:=40) (j:=16) (by decide) (by decide) (by decide) h
  exact (kept (spilled s) (fun x h hs =>
    e.unaliased x (.inl hs) (requestRange (j:=40) (by decide) h))).trans e.fields.peer


end Libp2p.GSSendExt.X86_64
