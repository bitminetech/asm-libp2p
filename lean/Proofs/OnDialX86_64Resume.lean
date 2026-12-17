import Proofs.HeapAllocX86_64Start
import Proofs.OnDialX86_64Initial
namespace Libp2p.OnDial.X86_64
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




theorem resume (e : Boundary r b s q) (d : Live s t (b+58)) (mem : t.mem = allocated b s q)
    (h : Stable (Core s q) (ins s) (allocated b s q))
    (v : View read (ptr s) (frame s+48) q.allocation (allocated b s q) (word (OnDial.start q))) :
    ∃ u, Part r b s q (resumePath) t u ∧ Live s u (if offset q = 0#64 then b+103 else b+153) ∧ u.mem = allocated b s q ∧ u.regs.rdi = ptr s ∧ u.regs.rsi = arg s ∧ u.regs.rdx = out s ∧ u.regs.rcx = offset q ∧ u.regs.r8 = word q.count ∧ u.regs.r9 = cursor (out s) q ∧ u.regs.r10 = word (room q) ∧ u.regs.r11 = q.token := by
  have regs := d.regs
  unfold Kept at regs
  have hst := extend h
  have delta := allChanges hst
  have im := loaded e delta
  have size := (actionBounds e.valid).1
  have c := (actionRead e h 16 (by omega)).trans e.fields.count
  have z : read (allocated b s q) (out s) = word q.size := by
    simpa [word] using (actionRead e h 0 (by omega)).trans (show read s.mem (out s+word 0) = word q.size by simpa [word] using e.fields.size)
  have token := (eventRead e hst 16 (by decide)).trans e.fields.token
  have val : read (allocated b s q) (frame s+48) = offset q := v.1
  have space := available e.valid
  have k0 := keep0 e hst
  have k8 := keep8 e hst
  have k16 := keep16 e hst
  have g0 := (e.stack 0 (by decide)).1
  have g8 := (e.stack 8 (by decide)).1
  have g16 := (e.stack 16 (by decide)).1
  have g48 := (e.stack 48 (by decide)).1
  have gt := (e.eventR 16 (by decide))
  have gs := (e.actions 0 (by omega)).1
  have gc := (e.actions 16 (by omega)).1
  have ca : canonical (b+153#64) = true := e.cCopy

  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im c z token val space k0 k8 k16 g0 g8 g16 g48 gt gs gc ca
  let path := resumePath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if offset q = 0#64 then b+103 else b+153) ∧ (roll t path).mem = allocated b s q ∧ (roll t path).regs.rdi = ptr s ∧ (roll t path).regs.rsi = arg s ∧ (roll t path).regs.rdx = out s ∧ (roll t path).regs.rcx = offset q ∧ (roll t path).regs.r8 = word q.count ∧ (roll t path).regs.r9 = cursor (out s) q ∧ (roll t path).regs.r10 = word (room q) ∧ (roll t path).regs.r11 = q.token := by
    by_cases hz : offset q = 0#64 <;> simp [path,resumePath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,c,z,token,val,space,k0,k8,k16,g0,g8,g16,g48,gt,gs,gc,ca,cursor,hz,OnStreamClose.X86_64.neFlag,OnStreamClose.X86_64.eqFlag,
      event,eventAt,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
    all_goals bv_omega
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part AtIndex
  rw [← show trace t (resumePath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.OnDial.X86_64
