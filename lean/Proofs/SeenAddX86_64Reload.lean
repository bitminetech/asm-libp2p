import Proofs.SeenAddX86_64Header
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

theorem reload (e : Boundary r b s q) (d : Live s t (b+84)) (mem : t.mem = indexed b s q) :
    ∃ u, Part r b s q (reloadPath) t u ∧ Live s u (b+119) ∧ u.mem = returned b s q ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.regs.rcx = word q.head ∧ u.regs.r8 = row (ptr s) q := by
  have regs := d.regs
  unfold Kept at regs
  have h := (afterAdd e).rest e
  have ch := allChanges h
  have done := allChanges ((afterOutput e).rest e)
  have im := loaded e ch
  have im' := loaded e done
  have data := (argKeep e ch 24 (by decide)).trans e.fields.entry
  have off := ((afterOutput e).header e 1368 (by decide)).trans e.fields.table
  have h0 := keep0 e h
  have g0 := (e.stack 0 (by decide)).1
  have h1 := keep8 e h
  have g1 := (e.stack 8 (by decide)).1
  have h2 := keep16 e h
  have g2 := (e.stack 16 (by decide)).1
  have ir := (e.inputR 24 (by decide))
  have wr := e.outputW
  have sr := (e.stateRights 1368 (by have := e.valid.header; omega)).1
  have comm : word q.head * 96 + (word q.entries + ptr s) = ptr s + (word q.head*96 + word q.entries) := by bv_omega
  unfold returned at im' off
  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im im' data off h0 g0 h1 g1 h2 g2 ir wr sr comm
  let path := reloadPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+119) ∧ (roll t path).mem = returned b s q ∧ ptr (roll t path) = ptr s ∧ arg (roll t path) = arg s ∧ (roll t path).regs.rcx = word q.head ∧ (roll t path).regs.r8 = row (ptr s) q := by
    simp [path,reloadPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,im',data,off,h0,g0,h1,g1,h2,g2,ir,wr,sr,comm,returned,row,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (reloadPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.SeenAdd.X86_64
