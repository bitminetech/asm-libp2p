import Proofs.McPutX86_64Record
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

theorem keyEndRun (e : Boundary r b s q) (d : Live s t (b+110)) (mem : t.mem = m)
    (h : Plan b s q m) (st : ptr t = ptr s) (input : arg t = arg s) (head : t.regs.rcx = word q.head) (record : t.regs.r8 = row (ptr s) q) :
    ∃ u, Part r b s q (keyEndPath) t u ∧ Live s u (b+145) ∧ u.mem = keyEndMem s q m ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.regs.rcx = word q.head ∧ u.regs.r8 = row (ptr s) q := by
  have regs := d.regs
  unfold Kept at regs
  have ch := allChanges (h.rest e)
  have im := loaded e ch
  have v4 := (argKeep e ch 104 (by decide)).trans e.fields.id3
  have r4 := (e.inputR 104 (by decide))
  have w4 := (rowWrite e 32 (by unfold stride;omega))
  have h4 := h.record e 32 (by unfold stride; omega) q.id3
  have ch := allChanges (h4.rest e)
  have im4 := loaded e ch
  have v5 := (argKeep e ch 112 (by decide)).trans e.fields.topic
  have r5 := (e.inputR 112 (by decide))
  have w5 := (rowWrite e 40 (by unfold stride;omega))
  have h5 := h4.record e 40 (by unfold stride; omega) q.topic
  have ch := allChanges (h5.rest e)
  have im5 := loaded e ch
  have v6 := (argKeep e ch 120 (by decide)).trans e.fields.data
  have r6 := (e.inputR 120 (by decide))
  have w6 := (rowWrite e 48 (by unfold stride;omega))
  have h6 := h5.record e 48 (by unfold stride; omega) q.payload
  have ch := allChanges (h6.rest e)
  have im6 := loaded e ch
  have v7 := (argKeep e ch 128 (by decide)).trans e.fields.dataLength
  have r7 := (e.inputR 128 (by decide))
  have w7 := (rowWrite e 56 (by unfold stride;omega))

  simp [word,read,write,ptr,arg,link,BitVec.add_assoc] at st input head record im v4 r4 w4 im4 v5 r5 w5 im5 v6 r6 w6 im6 v7 r7 w7
  let path := keyEndPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+145) ∧ (roll t path).mem = keyEndMem s q m ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = arg s ∧ (roll t path).regs.rcx = word q.head ∧ (roll t path).regs.r8 = row (ptr s) q := by
    simp [path,keyEndPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,link,word,regs,
      st,input,head,record,im,v4,r4,w4,im4,v5,r5,w5,im5,v6,r6,w6,im6,v7,r7,w7,keyEndMem,OnStreamClose.X86_64.zero,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      show Value.trunc .d 0#64 = 0#64 by decide,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (keyEndPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.McPut.X86_64
