import Proofs.OnPartialScoreX86_64Start
namespace Libp2p.OnPartialScore.X86_64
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


theorem inspectTopic (e : Boundary r b s q) (d : Live s t (b+94)) (mem : t.mem = located b s q) :
    ∃ u, Part r b s q (inspectPath) t u ∧ Live s u (if topic q = 18446744073709551615#64 then b+153 else b+105) ∧ u.mem = located b s q := by
  have regs := d.regs
  unfold Kept at regs
  have st := restStack (locationSafe b s q) q
  have im := loaded e (allChanges st)
  have g32 := (e.stack 32 (by decide)).1
  have value : read (located b s q) (frame s+32) = topic q := stored _ _ _
  have ca : canonical (b+153#64) = true := e.cQuit
  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im value g32 ca
  let path := inspectPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if topic q = 18446744073709551615#64 then b+153 else b+105) ∧ (roll t path).mem = located b s q := by
    by_cases hz : topic q = 18446744073709551615#64 <;> simp [path,inspectPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,value,g32,ca,OnStreamClose.X86_64.eqFlag,hz,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (inspectPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem scoreBuffer (e : Boundary r b s q) (d : Live s t (b+105)) (mem : t.mem = located b s q) :
    ∃ u, Part r b s q (preparePath) t u ∧ Live s u (if q.decision = 1#64 then b+141 else b+148) ∧ u.mem = prepared b s q ∧ ptr u = ptr s ∧ arg u = frame s+24 := by
  have regs := d.regs
  unfold Kept at regs
  have st := restStack (locationSafe b s q) q
  have im := loaded e (allChanges st)
  have g0 := (e.stack 0 (by decide)).1
  have g8 := (e.stack 8 (by decide)).1
  have g40 := (e.stack 40 (by decide)).2
  have state := keep0 e st
  have src := keep8 e st
  have control := decisionValue e (scratchWrites (locationSafe b s q))
  have im1 := loaded e (allChanges (restStack (preparedSafe b s q) q))
  have gr := e.decisionR
  have ca : canonical (b+148#64) = true := e.cReject
  simp [prepared,word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im g0 g8 g40 state src control im1 gr ca
  let path := preparePath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if q.decision = 1#64 then b+141 else b+148) ∧ (roll t path).mem = prepared b s q ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = frame s+24 := by
    by_cases hz : q.decision = 1#64 <;> simp [path,preparePath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,g0,g8,g40,state,src,control,im1,gr,ca,OnStreamClose.X86_64.neFlag,prepared,hz,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (preparePath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.OnPartialScore.X86_64
