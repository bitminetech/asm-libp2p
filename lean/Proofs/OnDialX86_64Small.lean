import Proofs.HeapAllocX86_64Start
import Proofs.OnDialX86_64Resume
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




theorem below (f : Flags) (a b : Val) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a < b) := by
  have h := OnStreamClose.X86_64.aeFlag f a b
  simp [Cc.eval,BitVec.lt_def] at h ⊢
  exact h

theorem small (e : Boundary r b s q) (d : Live s t (b+103)) (mem : t.mem = allocated b s q)
    (h : Stable (Rest s q) (ins s) (allocated b s q))
    (r2 : t.regs.rdx = out s) (r4 : t.regs.r8 = word q.count) (r5 : t.regs.r9 = cursor (out s) q) (r6 : t.regs.r10 = word (room q)) (r7 : t.regs.r11 = q.token) :
    ∃ u, Part r b s q (smallPath) t u ∧ Live s u (if room q < 32 then b+378 else b+113) ∧ u.mem = allocated b s q ∧ u.regs.rdx = out s ∧ u.regs.r8 = word q.count ∧ u.regs.r9 = cursor (out s) q ∧ u.regs.r11 = q.token := by
  have regs := d.regs
  unfold Kept at regs
  have im := loaded e (allChanges h)
  have rn : room q % 18446744073709551616 = room q := roomNat e.valid
  have ca : canonical (b+378#64) = true := e.cExit

  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im r2 r4 r5 r6 r7 ca
  let path := smallPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (if room q < 32 then b+378 else b+113) ∧ (roll t path).mem = allocated b s q ∧ (roll t path).regs.rdx = out s ∧ (roll t path).regs.r8 = word q.count ∧ (roll t path).regs.r9 = cursor (out s) q ∧ (roll t path).regs.r11 = q.token := by
    by_cases hz : room q < 32 <;> simp [path,smallPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,r2,r4,r5,r6,r7,ca,rn,hz,Nat.not_le,Nat.not_lt,show (32#64).toNat = 32 by decide,below,BitVec.lt_def,
      event,eventAt,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part AtIndex
  rw [← show trace t (smallPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.OnDial.X86_64
