import Proofs.ScoreValidX86_64Read
namespace Libp2p.ScoreValid.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Delivery} {xs : List Delivery}



theorem eventEq {x y : Cpu} (b : Word) (d : ScoreDelivery.Request)
    (a : x.regs.rdi = y.regs.rdi) (k : x.regs.rsi = y.regs.rsi) (h : x.regs.rsp = y.regs.rsp) :
    ScoreDelivery.X86_64.events b x d = ScoreDelivery.X86_64.events b y d := by
  simp only [ScoreDelivery.X86_64.events,ScoreDelivery.X86_64.visits,ScoreDelivery.X86_64.firstTrace,ScoreDelivery.X86_64.firstBlock,ScoreDelivery.X86_64.meshBlock,ScoreDelivery.X86_64.meshTrace,ScoreDelivery.X86_64.returnTrace,a,k,h]

theorem keepTrans (h : Kept s t) (l : Kept t u) : Kept s u := by
  unfold Kept at *
  obtain ⟨a,b,c,d,e,f,g,k,j⟩ := h
  simpa only [a,b,c,d,e,f,g,k,j] using l

theorem preserved (h : ScoreDelivery.X86_64.ABI s t) :
    Kept s t ∧ t.rip = ret s ∧ t.regs.rsp = s.regs.rsp+8 ∧ t.ms = none := by
  obtain ⟨pc,sp,ms,saved⟩ := h
  simp only [ScoreDelivery.X86_64.saved,Prod.mk.injEq] at saved
  obtain ⟨a,b,c,d,e,f,g,h,_,j⟩ := saved
  exact ⟨⟨a,b,c,d,e,f,g,h,j⟩,pc,sp,ms⟩

theorem dataAfter (e : Boundary r b s q) (member : x ∈ q.rows)
    (st : Saved s q m) (a : Word) (xs : List Delivery) :
    Saved s q (after b s q.cfg a x xs m) ∧
    peek (after b s q.cfg a x xs m) (slot s+8) = a+2 ∧
    peek (after b s q.cfg a x xs m) (slot s+16) = word xs.length := by
  let n := save b s (prepare write (arg s) a x xs m)
  have d := going st x xs b a
  have sep (i j : Nat) (hi : i+8 ≤ 64) (hj : j+8 ≤ 64) (lt : i+8 ≤ j ∨ j+8 ≤ i)
      (p : Mem) (v : Word) :
      peek (poke p (frame s+word j) v) (frame s+word i) = peek p (frame s+word i) :=
    freshWord v (fun _ h => apart hi hj lt h)
  have pos : peek n (slot s+8) = a+2 := by
    simp [n,save,prepare,arg,slotEq,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    have h := sep 16 0 (by decide) (by decide) (by decide)
    simp [word] at h
    refine (h _ _).trans ?_
    refine (sep 16 32 (by decide) (by decide) (by decide) _ _).trans ?_
    refine (sep 16 24 (by decide) (by decide) (by decide) _ _).trans ?_
    exact readStored _ _ _
  have cnt : peek n (slot s+16) = word xs.length := by
    simp [n,save,prepare,arg,slotEq,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    have h := sep 24 0 (by decide) (by decide) (by decide)
    simp [word] at h
    refine (h _ _).trans ?_
    refine (sep 24 32 (by decide) (by decide) (by decide) _ _).trans ?_
    exact readStored _ _ _
  have local1 (y : Val) (z : AtByte (slot s+8) 8 y) : localBytes s y := by
    apply stackRange (j:=16) (by decide)
    simpa [slotEq,word,BitVec.add_assoc] using z
  have local2 (y : Val) (z : AtByte (slot s+16) 8 y) : localBytes s y := by
    apply stackRange (j:=24) (by decide)
    simpa [slotEq,word,BitVec.add_assoc] using z
  have delta : Stable (Region s.regs.rdi q.cfg.size) n
      (ScoreDelivery.reference .x86_64 write s.regs.rdi (charge q.cfg x) n) := by
    unfold ScoreDelivery.reference
    split
    · have first : Stable (Region s.regs.rdi q.cfg.size) n
          (ScoreDelivery.firstStep .x86_64 write s.regs.rdi (charge q.cfg x) n) := by
        unfold ScoreDelivery.firstStep
        split
        · exact unchanged n _
        exact changed (unchanged n _) _ _ (e.counters x member 24 (by simp))
      unfold ScoreDelivery.meshStep
      split
      · exact changed (first) _ _ (e.counters x member 32 (by simp))
      exact first
    exact unchanged n _
  exact ⟨thenWrite d (widen delta (fun _ z => .inr (.inr z))),
      (kept delta (fun y z => e.disjoint _ (local1 y z))).trans pos,
      (kept delta (fun y z => e.disjoint _ (local2 y z))).trans cnt⟩

end Libp2p.ScoreValid.X86_64
