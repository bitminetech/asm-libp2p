import Proofs.CtlIdontwantRISCV64Budget
import Proofs.CtlIdontwantRISCV64Loop
import Proofs.CtlIdontwantRISCV64Decision
import Proofs.CtlIdontwantRISCV64Flow
noncomputable section
namespace Libp2p.CtlIdontwant.RISCV64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte subrange)
variable {left head : Word} {o : Response}

variable {m : Machine} {q : Request}

def accept (c : Call) (p : Mapping) (m : Machine) (left head : Word) (o : Response) :=
  let v := (storeWord p) m (c.actions+32) (left-1)
  if usable o then insert c.q (storeWord p) (storeByte p) c.actions c.ring head o v else v

def takeTrace (c : Call) (head : Word) (o : Response) :=
  phase c absentPath ++ phase c pickPath ++ phase c spendPath ++ phase c sizePath ++
    (if usable o then insertTrace c o head else [])

theorem takeID {j : Nat} (e : Boundary c p s) (hb : head < c.q.slots) (found : o.found = 1)
    (hit : o.key = 10) (slice : Slice c.q o)
    (h : Inv c.ring m c p s t j (.report o))
    (z : Ready (storage c p s) c.q m left head) :
    ∃ u, Segment c.base c.caller t (takeTrace c head o) u ∧
      Waiting c p s u (accept c p m left head o) 113 o.next ∧
      Ready (storage c p s) c.q (accept c p m left head o) (left-1) (nextHead c.q head o) ∧
      nextHead c.q head o < c.q.slots := by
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

def Finished (c : Call) (p : Mapping) (s t : Machine) (m : Machine) :=
  ExitAt c p s t m ∧ ∃ left head, Ready (storage c p s) c.q m left head

theorem executeSearch {n : Nat} {f : Stage} {xs : List Round} {os : List Response}
    (e : Boundary c p s) (hb : head < c.q.slots) (h : Fits c.q n)
    (inv : Inv c.ring m c p s t n f)
    (z : Ready (storage c p s) c.q m left head)
    (sch : Search c.q n f left head xs os) :
    ∃ u, Segment c.base c.caller t (xs.flatMap (roundTrace c)) u ∧
      Finished c p s u (applyIDs c.q (storeWord p) (storeByte p) c.actions c.ring os left head m) := by
  induction sch generalizing t m with
  | done path _ stop =>
    obtain ⟨v,a,mid,_⟩ := executePath e (currentData e z) h inv path
    obtain ⟨u,d,ex⟩ := ifNotFound stop e mid z
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,roundTrace,decisionTrace,applyIDs]
    exact ⟨u,a.append d,ex,_,_,z⟩
  | @skip n f ls j o left head xs os path _ found other fits _ ih =>
    obtain ⟨v,a,mid,_⟩ := executePath e (currentData e z) h inv path
    obtain ⟨w,d,ok⟩ := ifFound found e mid z
    obtain ⟨x,d1,wait⟩ := ifNotSelected other e ok z
    obtain ⟨y,d2,loop⟩ := restartScan (o:=o) e wait z
    obtain ⟨u,tail,ex⟩ := ih hb fits loop z
    exact ⟨u,(a.append ((d.append d1).append d2)).append tail,ex⟩
  | @last n f ls j o left head path _ found hit slice stop =>
    obtain ⟨v,a,mid,_⟩ := executePath e (currentData e z) h inv path
    obtain ⟨w,d,wait,z1,_⟩ := takeID e hb found hit slice mid z
    obtain ⟨u,d1,ex⟩ := ifExhausted (o:=o) stop e wait z1
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,roundTrace,decisionTrace,
      ↓reduceIte,applyIDs]
    exact ⟨u,a.append (d.append d1),ex,_,_,z1⟩
  | @more n f ls j o left head xs os path _ found hit slice again fits _ ih =>
    obtain ⟨v,a,mid,_⟩ := executePath e (currentData e z) h inv path
    obtain ⟨w,d,wait,z1,bound⟩ := takeID e hb found hit slice mid z
    obtain ⟨x,d1,reload⟩ := ifNotExhausted (o:=o) again e wait z1
    obtain ⟨y,d2,loop⟩ := restartScan (o:=o) e reload z1
    obtain ⟨u,tail,ex⟩ := ih bound fits loop z1
    simp only [List.flatMap_cons,roundTrace,decisionTrace,Bool.false_eq_true,↓reduceIte,applyIDs]
    exact ⟨u,(a.append ((d.append d1).append d2)).append tail,ex⟩

end Libp2p.CtlIdontwant.RISCV64
