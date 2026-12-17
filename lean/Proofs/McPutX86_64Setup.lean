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

def setupPath : List (Fin 57) := [38, 39, 40, 41]

theorem setupRun (e : Boundary r b s q) (d : Live s t (b+165)) (mem : t.mem = filled b s q) (st : ptr t = ptr s) (input : arg t = arg s) (head : t.regs.rcx = word q.head) (record : t.regs.r8 = row (ptr s) q) :
    ∃ u, Part r b s q (setupPath) t u ∧ Live s u (b+178) ∧ u.mem = filled b s q ∧ ptr u = ptr s ∧ u.regs.rcx = word q.head ∧ u.regs.r8 = cursor (ptr s) q 0 ∧ u.regs.r9 = row (ptr s) q + word (stride q) ∧ u.regs.rax = 0 := by
  have regs := d.regs
  unfold Kept at regs
  have ch := allChanges ((filledPlan e).rest e)
  have im := loaded e ch
  have width := (argKeep e ch 56 (by decide)).trans e.fields.size
  have comm : word (stride q) + row (ptr s) q = row (ptr s) q + word (stride q) := BitVec.add_comm ..
  have rd := (e.inputR 56 (by decide))
  simp [word,read,write,ptr,arg,link,BitVec.add_assoc] at im width comm rd st input head record
  let path := setupPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+178) ∧ (roll t path).mem = filled b s q ∧ ptr (roll t path) = ptr s ∧ (roll t path).regs.rcx = word q.head ∧ (roll t path).regs.r8 = cursor (ptr s) q 0 ∧ (roll t path).regs.r9 = row (ptr s) q + word (stride q) ∧ (roll t path).regs.rax = 0 := by
    simp [path,setupPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,link,word,regs,
      im,width,comm,rd,st,input,head,record,cursor,OnStreamClose.X86_64.zero,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      show Value.trunc .d 0#64 = 0#64 by decide,OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (setupPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.McPut.X86_64
