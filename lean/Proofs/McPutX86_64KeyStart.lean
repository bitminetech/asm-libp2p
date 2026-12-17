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

theorem keyStartRun (e : Boundary r b s q) (d : Live s t (b+79)) (mem : t.mem = m)
    (h : Plan b s q m) (st : ptr t = ptr s) (input : arg t = arg s) (head : t.regs.rcx = word q.head) (record : t.regs.r8 = row (ptr s) q) :
    ∃ u, Part r b s q (keyStartPath) t u ∧ Live s u (b+110) ∧ u.mem = keyStartMem s q m ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.regs.rcx = word q.head ∧ u.regs.r8 = row (ptr s) q := by
  have regs := d.regs
  unfold Kept at regs
  have ch := allChanges (h.rest e)
  have im := loaded e ch
  have v0 := (argKeep e ch 72 (by decide)).trans e.fields.length
  have r0 := (e.inputR 72 (by decide))
  have w0 := (rowWrite e 0 (by unfold stride;omega))
  have h0 := h.record e 0 (by unfold stride; omega) (word q.length)
  have ch := allChanges (h0.rest e)
  have im0 := loaded e ch
  have v1 := (argKeep e ch 80 (by decide)).trans e.fields.id0
  have r1 := (e.inputR 80 (by decide))
  have w1 := (rowWrite e 8 (by unfold stride;omega))
  have h1 := h0.record e 8 (by unfold stride; omega) q.id0
  have ch := allChanges (h1.rest e)
  have im1 := loaded e ch
  have v2 := (argKeep e ch 88 (by decide)).trans e.fields.id1
  have r2 := (e.inputR 88 (by decide))
  have w2 := (rowWrite e 16 (by unfold stride;omega))
  have h2 := h1.record e 16 (by unfold stride; omega) q.id1
  have ch := allChanges (h2.rest e)
  have im2 := loaded e ch
  have v3 := (argKeep e ch 96 (by decide)).trans e.fields.id2
  have r3 := (e.inputR 96 (by decide))
  have w3 := (rowWrite e 24 (by unfold stride;omega))

  simp [word,read,write,ptr,arg,link,BitVec.add_assoc] at st input head record im v0 r0 w0 im0 v1 r1 w1 im1 v2 r2 w2 im2 v3 r3 w3
  let path := keyStartPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+110) ∧ (roll t path).mem = keyStartMem s q m ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = arg s ∧ (roll t path).regs.rcx = word q.head ∧ (roll t path).regs.r8 = row (ptr s) q := by
    simp [path,keyStartPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,link,word,regs,
      st,input,head,record,im,v0,r0,w0,im0,v1,r1,w1,im1,v2,r2,w2,im2,v3,r3,w3,keyStartMem,OnStreamClose.X86_64.zero,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      show Value.trunc .d 0#64 = 0#64 by decide,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (keyStartPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.McPut.X86_64
