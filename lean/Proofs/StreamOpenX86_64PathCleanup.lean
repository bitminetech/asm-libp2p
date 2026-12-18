import Proofs.HeapAllocX86_64Memory
import Proofs.StreamOpenX86_64Ranges
namespace Libp2p.StreamOpen.X86_64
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



theorem stepCleanup (e : Boundary r b s q) (d : Live s t (b+273))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m)
    (nz : slot q ≠ 0) (loc0 : Stable (localBytes s) n m) (val : read m (frame s+64) = slot q)  :
    ∃ v, Part r b s q cleanupPath t v ∧ Live s v (b+340) ∧
      v.mem = (write (write (write (write (write m (frame s+96) (conn q)) (frame s+72) (0)) (frame s+120) (0)) (frame s+80) (read n (ptr s+slot q+288))) (frame s+104) (conn q+1520)) ∧ v.regs.rdi = ptr s ∧ v.regs.rcx = ptr s+slot q ∧ v.regs.r8 = conn q := by
  have im := loaded e (allChanges st)
  have regs := d.regs
  unfold Kept at regs
  have g1 := (e.stack 32 (by decide)).1
  have v1 := keep32 e st
  have g2 := (e.stack 64 (by decide)).1
  have g3 := (e.stack 40 (by decide)).1
  have v3 := keep40 e st
  have g4 := e.inputR 0 (by decide)
  have ve := headerRead e st 0 (by decide)
  simp [word] at ve
  have v4 := ve.trans e.fields.connection
  have g5 := (e.stack 96 (by decide)).2
  have st1 := wrote st (p:=frame s+96) (v:=conn q) (fun _ h => .inl (by have key : frame s+96 = frame s+64+word 32 := (by unfold word; bv_omega); rw [key] at h; exact sub 32 (by decide) h))
  have im5 := loaded e (allChanges st1)
  have loc1 := wrote loc0 (p:=frame s+96) (v:=conn q) (fun _ h => sub 96 (by decide) h)
  have g6 := (e.stack 72 (by decide)).2
  have st2 := wrote st1 (p:=frame s+72) (v:=0) (fun _ h => .inl (by have key : frame s+72 = frame s+64+word 8 := (by unfold word; bv_omega); rw [key] at h; exact sub 8 (by decide) h))
  have im6 := loaded e (allChanges st2)
  have loc2 := wrote loc1 (p:=frame s+72) (v:=0) (fun _ h => sub 72 (by decide) h)
  have g7 := (e.stack 120 (by decide)).2
  have st3 := wrote st2 (p:=frame s+120) (v:=0) (fun _ h => .inl (by have key : frame s+120 = frame s+64+word 56 := (by unfold word; bv_omega); rw [key] at h; exact sub 56 (by decide) h))
  have im7 := loaded e (allChanges st3)
  have loc3 := wrote loc2 (p:=frame s+120) (v:=0) (fun _ h => sub 120 (by decide) h)
  have g8 := (slotAccess e nz 288 (by decide)).1
  have val8 := loc3.read (fun _ h g => e.stackApart _ (.inl g) (slotWithin (s:=s) e.valid nz 288 (by decide) h))
  have g9 := (e.stack 80 (by decide)).2
  have st4 := wrote st3 (p:=frame s+80) (v:=read n (ptr s+slot q+288)) (fun _ h => .inl (by have key : frame s+80 = frame s+64+word 16 := (by unfold word; bv_omega); rw [key] at h; exact sub 16 (by decide) h))
  have im9 := loaded e (allChanges st4)
  have loc4 := wrote loc3 (p:=frame s+80) (v:=read n (ptr s+slot q+288)) (fun _ h => sub 80 (by decide) h)
  have g10 := (e.stack 104 (by decide)).2
  have st5 := wrote st4 (p:=frame s+104) (v:=conn q+1520) (fun _ h => .inl (by have key : frame s+104 = frame s+64+word 40 := (by unfold word; bv_omega); rw [key] at h; exact sub 40 (by decide) h))
  have im10 := loaded e (allChanges st5)
  have loc5 := wrote loc4 (p:=frame s+104) (v:=conn q+1520) (fun _ h => sub 104 (by decide) h)
  have swap := show slot q + ptr s = ptr s + slot q from BitVec.add_comm _ _
  have swap2 := show ∀ k, slot q + (ptr s + k) = ptr s + (slot q + k) from fun _ => by bv_omega
  simp [word,read,write,ptr,arg,out,BitVec.add_assoc] at g1 v1 g2 g3 v3 g4 v4 g5 im5 g6 im6 g7 im7 g8 val8 g9 im9 g10 im10 swap swap2 val im
  let v := roll t cleanupPath
  have test : Located b t cleanupPath ∧ trace t cleanupPath = cleanupPath.map (event b s q) ∧
      (∀ o ∈ cleanupPath.map (event b s q), permits r o) ∧
      Live s v (b+340) ∧
      v.mem = (write (write (write (write (write m (frame s+96) (conn q)) (frame s+72) (0)) (frame s+120) (0)) (frame s+80) (read n (ptr s+slot q+288))) (frame s+104) (conn q+1520)) ∧ v.regs.rdi = ptr s ∧ v.regs.rcx = ptr s+slot q ∧ v.regs.r8 = conn q := by
    simp [v,cleanupPath,d.pc,d.running,d.sp,mem,g1,v1,g2,g3,v3,g4,v4,g5,im5,g6,im6,g7,im7,g8,val8,g9,im9,g10,im10,swap,swap2,val,im,live_iff,regs,val,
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

end Libp2p.StreamOpen.X86_64
