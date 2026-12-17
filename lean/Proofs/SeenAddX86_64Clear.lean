import Proofs.SeenAddX86_64Record
namespace Libp2p.SeenAdd.X86_64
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

theorem clearRun (e : Boundary r b s q) (d : Live s t (b+182)) (mem : t.mem = m)
    (h : Plan b s q m) (st : ptr t = ptr s) (input : arg t = arg s) (head : t.regs.rcx = word q.head) (record : t.regs.r8 = row (ptr s) q) :
    ∃ u, Part r b s q (clearPath) t u ∧ Live s u (b+200) ∧ u.mem = clearMem s q m ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.regs.rcx = word q.head ∧ u.regs.r8 = row (ptr s) q := by
  have regs := d.regs
  unfold Kept at regs
  have ch := allChanges (h.rest e)
  have im := loaded e ch
  have w8 := (rowWrite e 56 (by decide))
  have h8 := h.record e 56 (by decide) 0
  have ch := allChanges (h8.rest e)
  have im8 := loaded e ch
  have w9 := (rowWrite e 72 (by decide))
  have h9 := h8.record e 72 (by decide) 0
  have ch := allChanges (h9.rest e)
  have im9 := loaded e ch
  have w10 := (rowWrite e 80 (by decide))
  have h10 := h9.record e 80 (by decide) 0
  have ch := allChanges (h10.rest e)
  have im10 := loaded e ch
  have w11 := (rowWrite e 88 (by decide))

  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at st input head record im w8 im8 w9 im9 w10 im10 w11
  let path := clearPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+200) ∧ (roll t path).mem = clearMem s q m ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = arg s ∧ (roll t path).regs.rcx = word q.head ∧ (roll t path).regs.r8 = row (ptr s) q := by
    simp [path,clearPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      st,input,head,record,im,w8,im8,w9,im9,w10,im10,w11,clearMem,OnStreamClose.X86_64.zero,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      show Value.trunc .d 0#64 = 0#64 by decide,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (clearPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.SeenAdd.X86_64
