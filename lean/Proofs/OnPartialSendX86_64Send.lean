import Proofs.OnPartialSendX86_64Calls
import Proofs.OnPartialSendX86_64Slot
namespace Libp2p.OnPartialSend.X86_64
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


theorem loadedAll {n : Mem} (e : Boundary r b s q) (h : Stable (allBytes s q) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.protectedCode _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩




theorem sendArgs (e : Boundary r b s q) (d : Live s t (b+241)) (mem : t.mem = ready b s q) (src : arg t = descriptor (arg s) q) :
    ∃ u, Part r b s q (sendPath) t u ∧ Calling s u (b+29520) ∧ u.mem = passed b s q ∧ ptr u = ptr s ∧ arg u = descriptor (arg s) q ∧ out u = out s := by
  have regs := d.regs
  unfold Kept at regs
  have st := restStack (readySafe b s q) q
  have im := loaded e (allChanges st)
  have g40 := (e.stack 40 (by decide)).1
  have dest := (e.destR)
  have off := slotRead b s q
  have safe := chain (weaken (allChanges st) (Q:=allBytes s q) (fun _ h => .inl h)) (weaken (submitSafe b s q) (fun _ h => .inr (.inl h)))
  have im2 := loadedAll e safe
  have use0 := (keptSlot e 0 (by decide)).trans (by simpa [word] using keep0 e st : _ = ptr s)
  have g0 := (e.stack 0 (by decide)).1
  have use16 := (keptSlot e 16 (by decide)).trans (by simpa [word] using keep16 e st : _ = out s)
  have g16 := (e.stack 16 (by decide)).1
  have gl := e.linkW
  have ca : canonical (b+29520#64) = true := e.cOk
  simp [submitted,word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im g40 dest off src im2 use0 g0 use16 g16 gl ca
  let path := sendPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Calling s (roll t path) (b+29520) ∧ (roll t path).mem = passed b s q ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = descriptor (arg s) q ∧ out (roll t path) = out s := by
    simp [path,sendPath,Calling,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,g40,dest,off,src,im2,use0,g0,use16,g16,gl,ca,passed,submitted,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.neFlag]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (sendPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)

theorem sendCall (e : Boundary r b s q) (d : Live s t (b+241)) (mem : t.mem = ready b s q) (src : arg t = descriptor (arg s) q)
    {f : Bool} (sel : selection q = some f) :
    ∃ u, Part r b s q sendPath t u ∧ Held s u ∧
      AtCall s u (b+29520) (b+264) (ptr s) (arg s+offset f) (passed b s q) ∧ out u = out s := by
  obtain ⟨u,part,h,memory,state,input,output⟩ := sendArgs e d mem src
  rw [descriptor,descriptor_selected sel] at input
  have back : ret u = b+264 := by
    rw [ret,memory,h.2.2.1]
    exact stored (submitted b s q) (link s) (b+264)
  have ctr : u.mxcsr = s.mxcsr := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨u,part,h.2.2.2,⟨h.1,h.2.1,h.2.2.1,back,state,input,memory,ctr⟩,output⟩

end Libp2p.OnPartialSend.X86_64
