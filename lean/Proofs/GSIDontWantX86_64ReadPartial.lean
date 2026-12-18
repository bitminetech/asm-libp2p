import Proofs.GSIDontWantX86_64Threshold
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
theorem readPartial (e : Boundary r b s q) (d : Live s t (b+129)) (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m) (p : ptr t = ptr s) (src : arg t = arg s) (num : t.regs.rdx = count) (ix : t.regs.rcx = cur) (loc : t.regs.r8 = cell) (fl : t.regs.r10 = x.packet.push.flags) (subscribed : t.regs.r11 = x.membership) :
    ∃ u, Part r b s cur cell (partialPath) t u ∧ Live s u (if partialMask q x = 0 then b+142 else b+194) ∧ u.mem = m ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.regs.rdx = count ∧ u.regs.rcx = cur ∧ u.regs.r8 = cell := by
  have regs := d.regs
  unfold Kept at regs
  have im := loaded e (allChanges st)
  have gr := (e.maskR)
  have val : read m (arg s+32) = mask q := (headerRead e st 32 (by decide)).trans e.fields.2.2.2.2.2.2.2.1
  have ca := e.cSkip

  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im p src num ix loc gr val fl subscribed ca
  let path := partialPath
  have test : Located b t path ∧
      trace t path = path.map (event b s cur cell) ∧
      (∀ o ∈ path.map (event b s cur cell), permits r o) ∧
      Live s (roll t path) (if partialMask q x = 0 then b+142 else b+194) ∧ (roll t path).mem = m ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = arg s ∧ (roll t path).regs.rdx = count ∧ (roll t path).regs.rcx = cur ∧ (roll t path).regs.r8 = cell := by
    by_cases hz : partialMask q x = 0#64 <;> unfold partialMask at hz <;> simp [path,partialPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,p,src,num,ix,loc,gr,val,fl,subscribed,ca,hz,BitVec.and_comm (x.packet.push.flags >>> 2) x.membership,partialMask,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.neFlag]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (partialPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.GSIDontWant.X86_64
