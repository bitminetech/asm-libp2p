import Proofs.CtlIdontwantARM64Budget
import Proofs.CtlIdontwantARM64Loop
import Proofs.CtlIdontwantARM64Decision
import Proofs.CtlIdontwantARM64Flow
namespace Libp2p.CtlIdontwant.ARM64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 9500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


open SeenFind (AtByte)
variable {left head : Word} {o : Response}


def accept (s : State) (q : Request) (m : Memory) (left head : Word) (o : Response) :=
  let v := write m ((arg s)+32) (left-1)
  if usable o then insert q write putByte (arg s) (ring s) head o v else v

def takeTrace (b : Word) (s : State) (q : Request) (head : Word) (o : Response) :=
  phase b s q absentPath ++ phase b s q pickPath ++ phase b s q spendPath ++ phase b s q sizePath ++
    (if usable o then insertTrace b s q o head else [])

theorem takeID {j : Nat} (e : CallBoundary b s q) (hb : head < q.slots) (found : o.found = 1)
    (hit : o.key = 10) (slice : Slice q o)
    (h : Inv (ring s) b {s with mem := m} t q j (.report o))
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment b t (takeTrace b s q head o) u ∧
      Waiting b s u q (accept s q m left head o) 488 o.next ∧
      Ready (storage s q) q (accept s q m left head o) (left-1) (nextHead q head o) ∧
      nextHead q head o < q.slots := by
  obtain ⟨v,a,first⟩ := ifFound found e h z
  obtain ⟨w,b1,second⟩ := ifSelected hit e first z
  obtain ⟨x,c1,third⟩ := spendBudget (o:=o) e second z
  have zs := z.spend (laws e)
  unfold takeTrace accept nextHead
  by_cases good : usable o
  · simp only [if_pos good]
    obtain ⟨y,d,fourth⟩ := ifUsable (o:=o) ((usable_iff o).mp good) e third zs
    obtain ⟨fin,f,done,state⟩ := executeInsert e hb good slice fourth zs
    exact ⟨fin,(((a.append b1).append c1).append d).append f,done,state,bump_bound _ hb⟩
  simp only [if_neg good,List.append_nil]
  obtain ⟨y,d,done⟩ := ifNotUsable (o:=o) (mt (usable_iff o).mpr good) e third zs
  exact ⟨y,((a.append b1).append c1).append d,done,zs,hb⟩

def Finished (b : Word) (s t : State) (q : Request) (m : Memory) :=
  ExitAt b s t m ∧ ∃ left head, Ready (storage s q) q m left head

theorem executeSearch {n : Nat} {f : Stage} {xs : List Round} {os : List Response}
    (e : CallBoundary b s q) (hb : head < q.slots) (h : Fits q n)
    (inv : Inv (ring s) b {s with mem := m} t q n f)
    (z : Ready (storage s q) q m left head)
    (sch : Search q n f left head xs os) :
    ∃ u, Segment b t (xs.flatMap (roundTrace b s q)) u ∧
      Finished b s u q (applyIDs q write putByte (arg s) (ring s) os left head m) := by
  induction sch generalizing t m with
  | done path _ stop =>
    obtain ⟨v,a,mid,_⟩ := executePath (reader e z) h inv path
    obtain ⟨u,d,ex⟩ := ifNotFound stop e mid z
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,roundTrace,decisionTrace,applyIDs]
    exact ⟨u,a.append d,ex,_,_,z⟩
  | @skip n f ls j o left head xs os path _ found other fits _ ih =>
    obtain ⟨v,a,mid,_⟩ := executePath (reader e z) h inv path
    obtain ⟨w,d,ok⟩ := ifFound found e mid z
    obtain ⟨x,d1,wait⟩ := ifNotSelected other e ok z
    obtain ⟨y,d2,loop⟩ := restartScan (o:=o) e wait z
    obtain ⟨u,tail,ex⟩ := ih hb fits loop z
    exact ⟨u,(a.append ((d.append d1).append d2)).append tail,ex⟩
  | @last n f ls j o left head path _ found hit slice stop =>
    obtain ⟨v,a,mid,_⟩ := executePath (reader e z) h inv path
    obtain ⟨w,d,wait,z1,_⟩ := takeID e hb found hit slice mid z
    obtain ⟨u,d1,ex⟩ := ifExhausted (o:=o) stop e wait z1
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,roundTrace,decisionTrace,
      ↓reduceIte,applyIDs]
    exact ⟨u,a.append (d.append d1),ex,_,_,z1⟩
  | @more n f ls j o left head xs os path _ found hit slice again fits _ ih =>
    obtain ⟨v,a,mid,_⟩ := executePath (reader e z) h inv path
    obtain ⟨w,d,wait,z1,bound⟩ := takeID e hb found hit slice mid z
    obtain ⟨x,d1,reload⟩ := ifNotExhausted (o:=o) again e wait z1
    obtain ⟨y,d2,loop⟩ := restartScan (o:=o) e reload z1
    obtain ⟨u,tail,ex⟩ := ih bound fits loop z1
    simp only [List.flatMap_cons,roundTrace,decisionTrace,Bool.false_eq_true,↓reduceIte,applyIDs]
    exact ⟨u,(a.append ((d.append d1).append d2)).append tail,ex⟩

end Libp2p.CtlIdontwant.ARM64
