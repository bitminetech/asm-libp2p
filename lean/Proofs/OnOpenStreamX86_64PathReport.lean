import Proofs.HeapAllocX86_64Memory
import Proofs.OnOpenStreamX86_64ReportFields
namespace Libp2p.OnOpenStream.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


private theorem addressEq (out : Word) (q : Request) :
    out + (BitVec.ofNat 64 q.offset + BitVec.ofNat 64 (q.used+32)) - 32#64 =
      ShellEvent.dest out (action q) := by
  simp only [ShellEvent.dest,ShellEvent.Request.cursor,action,BitVec.ofNat_add]
  bv_omega

theorem stepReport (e : Boundary r b s q) (d : Live s t (b+394))
    (mem : t.mem = m) (st : Stable (Rest s q) (spilled s) m)
    (fit : ShellEvent.Fits (action q)) (reason : Word)
    (offset : read m (out s+8) = word q.offset)
    (count : read m (out s+16) = word (q.used+32))
    (why : read m (frame s+56) = reason)  :
    ∃ v, Part r b s q reportPath t v ∧ Live s v (b+439) ∧
      v.mem = (write (write m (ShellEvent.dest (out s) (action q)+16) q.tag) (ShellEvent.dest (out s) (action q)+24) reason) := by
  have im := loaded e (allChanges st)
  have regs := d.regs
  unfold Kept at regs
  have grant32 := (e.stack 48 (by decide)).1
  have read32 := keep48 e st
  obtain ⟨first,bound,_⟩ := actionSpan e.valid fit
  have grantAct8 := (e.actionAccess 8 (by omega)).1
  have grantAct16 := (e.actionAccess 16 (by omega)).1
  have grant24 := (e.stack 40 (by decide)).1
  have read24 := keep40 e st
  have eventR := (e.inputR 24 (by omega))
  have eventVal := (headerRead e st 24 (by omega)).trans e.fields.tag
  have gw1 := (actionGrant e fit 16 (by decide))
  have st1 := actionStore e.valid fit st 16 (by decide) q.tag
  have img1 := loaded e (allChanges st1)
  have grant40 := (e.stack 56 (by decide)).1
  have preserve := (holdReport (m:=m) e fit 16 (by decide) q.tag).trans why
  have gw2 := (actionGrant e fit 24 (by decide))
  simp [word,read,write,ptr,arg,out,BitVec.add_assoc] at grant32 read32 grantAct8 grantAct16 grant24 read24 eventR eventVal gw1 img1 grant40 preserve gw2 offset count im
  let v := roll t reportPath
  have test : Located b t reportPath ∧ trace t reportPath = reportPath.map (event b s q) ∧
      (∀ o ∈ reportPath.map (event b s q), permits r o) ∧
      Live s v (b+439) ∧
      v.mem = (write (write m (ShellEvent.dest (out s) (action q)+16) q.tag) (ShellEvent.dest (out s) (action q)+24) reason) := by
    simp [v,reportPath,d.pc,d.running,d.sp,mem,grant32,read32,grantAct8,grantAct16,grant24,read24,eventR,eventVal,gw1,img1,grant40,preserve,gw2,offset,count,im,live_iff,regs,addressEq,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.neFlag]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨v,?_,rest⟩
  unfold Part
  rw [← tr]
  exact loc.run e.code (tr.symm ▸ ok)

end Libp2p.OnOpenStream.X86_64
