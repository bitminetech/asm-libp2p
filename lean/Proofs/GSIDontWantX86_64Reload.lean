import Proofs.GSIDontWantX86_64Spill
namespace Libp2p.GSIDontWant.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


variable {cur cell count : Word} {x : Entry} {n : Nat}

theorem spillRead2 (s : Cpu) (cur : Word) (n : Nat) (cell : Word) (m : Mem) :
    read (spilled s cur n cell m) (frame s+16) = word n := by
  unfold spilled
  refine Eq.trans (readLater (a:=frame s) 16 32 (by decide) (by decide) _) ?_
  refine Eq.trans (readLater (a:=frame s) 16 24 (by decide) (by decide) _) ?_
  exact stored _ _ _

theorem spillRead3 (s : Cpu) (cur : Word) (n : Nat) (cell : Word) (m : Mem) :
    read (spilled s cur n cell m) (frame s+24) = cur := by
  unfold spilled
  refine Eq.trans (readLater (a:=frame s) 24 32 (by decide) (by decide) _) ?_
  exact stored _ _ _

theorem spillRead4 (s : Cpu) (cur : Word) (n : Nat) (cell : Word) (m : Mem) :
    read (spilled s cur n cell m) (frame s+32) = cell := by
  unfold spilled
  exact stored _ _ _
theorem reload (e : Boundary r b s q) (d : Live s t (b+170)) (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m) {before : Mem} (fx : Stable (edits s q) (spilled s cur n cell before) m) :
    ∃ u, Part r b s cur cell (restorePath) t u ∧ Live s u (b+194) ∧ u.mem = m ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.regs.rdx = word n ∧ u.regs.rcx = cur ∧ u.regs.r8 = cell := by
  have regs := d.regs
  unfold Kept at regs
  have im := loaded e (allChanges st)
  have v0 := keep0 e st
  have g0 := (e.stack 0 (by decide)).1
  have v1 := keep8 e st
  have g1 := (e.stack 8 (by decide)).1
  have v2 := (retained e fx 16 (by decide)).trans (spillRead2 s cur n cell before)
  have g2 := (e.stack 16 (by decide)).1
  have v3 := (retained e fx 24 (by decide)).trans (spillRead3 s cur n cell before)
  have g3 := (e.stack 24 (by decide)).1
  have v4 := (retained e fx 32 (by decide)).trans (spillRead4 s cur n cell before)
  have g4 := (e.stack 32 (by decide)).1

  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im v0 v1 g0 g1 v2 g2 v3 g3 v4 g4
  let path := restorePath
  have test : Located b t path ∧
      trace t path = path.map (event b s cur cell) ∧
      (∀ o ∈ path.map (event b s cur cell), permits r o) ∧
      Live s (roll t path) (b+194) ∧ (roll t path).mem = m ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = arg s ∧ (roll t path).regs.rdx = word n ∧ (roll t path).regs.rcx = cur ∧ (roll t path).regs.r8 = cell := by
    simp [path,restorePath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,v0,v1,g0,g1,v2,g2,v3,g3,v4,g4,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.neFlag]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (restorePath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.GSIDontWant.X86_64
