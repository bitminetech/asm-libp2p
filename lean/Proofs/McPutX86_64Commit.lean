import Proofs.McPutX86_64Loop
namespace Libp2p.McPut.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


def commitPath : List (Fin 57) := [50, 51, 52, 53]

def advanced (b : Word) (s : Cpu) (q : Request) := write (cleared b s q q.tx) (ptr s+1544) (word (nextHead q))

theorem advancePlan (e : Boundary r b s q) :
    Stable (Rest s q) (saved s) (advanced b s q) := by
  unfold advanced
  refine wrote ((clearedPlan e (Nat.le_refl _)).rest e) ?_
  intro _ h
  exact .inr (.inl (sub 1544 (by have := e.valid.header;omega) h))

theorem resultEq (b : Word) (s : Cpu) (q : Request) : result b s q =
    write (advanced b s q) (ptr s+1552) (word (remaining q+1)) := by
  simp only [result,reference,publish,advanced,cleared,filled,indexed,removed,id]

theorem resultPlan (e : Boundary r b s q) : Stable (Rest s q) (saved s) (result b s q) := by
  rw [resultEq]
  refine wrote (advancePlan e) ?_
  intro _ h
  exact .inr (.inl (sub 1552 (by have := e.valid.header;omega) h))

theorem countRead (e : Boundary r b s q) :
    read (advanced b s q) (ptr s+1552) = word (remaining q) := by
  refine Eq.trans ?_ ((clearedPlan e (Nat.le_refl _)).count e)
  have ch : Stable (Region (ptr s+1544) 8) (cleared b s q q.tx) (advanced b s q) :=
    wrote (self _ _) (p:=ptr s+1544) (v:=word (nextHead q)) (fun _ a => a)
  refine ch.read (p:=ptr s+1552) ?_
  rintro _ ⟨j,hj,rfl⟩ ⟨k,hk,eq⟩
  change ptr s+1552+word j = ptr s+1544+word k at eq
  unfold word at eq
  bv_omega

theorem commit (e : Boundary r b s q) (d : Live s t (b+205)) (mem : t.mem = cleared b s q q.tx)
    (st : ptr t = ptr s) (head : t.regs.rcx = word (nextHead q)) :
    ∃ u, Part r b s q (commitPath) t u ∧ Live s u (b+230) ∧ u.mem = result b s q := by
  have regs := d.regs
  unfold Kept at regs
  have ch := allChanges ((clearedPlan e (Nat.le_refl _)).rest e)
  have ch' := allChanges (advancePlan e)
  have im := loaded e ch
  have im' := loaded e ch'
  have count := countRead e
  have w1 := (e.stateRights 1544 (by have := e.valid.header; omega)).2
  have w2 := (e.stateRights 1552 (by have := e.valid.header; omega)).2
  have r2 := (e.stateRights 1552 (by have := e.valid.header; omega)).1
  unfold advanced at count im'
  simp [word,read,write,ptr,arg,link,BitVec.add_assoc] at st head im im' count r2 w1 w2
  let path := commitPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+230) ∧ (roll t path).mem = result b s q := by
    simp [path,commitPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,link,word,regs,
      st,head,im,im',count,r2,w1,w2,resultEq,advanced,BitVec.ofNat_add,show BitVec.ofNat 64 1 = 1#64 from rfl,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      show Value.trunc .d 0#64 = 0#64 by decide,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (commitPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.McPut.X86_64
