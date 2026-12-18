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



theorem stepFields (e : Boundary r b s q) (d : Live s t (b+340))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m)
    (loc0 : Stable (localBytes s) n m) (h0 : t.regs.rdi = ptr s) (h3 : t.regs.rcx = ptr s+slot q) (h4 : t.regs.r8 = conn q) :
    ∃ v, Part r b s q fieldsPath t v ∧ Live s v (b+400) ∧
      v.mem = (write (write (write (write m (frame s+88) (read n (ptr s+conn q+1520))) (frame s+176) (read n (ptr s+conn q+1528))) (frame s+184) (read n (ptr s+conn q+1544))) (frame s+192) (read n (ptr s+conn q+1464))) ∧ v.regs.rdi = ptr s ∧ v.regs.rcx = ptr s+slot q := by
  have im := loaded e (allChanges st)
  have regs := d.regs
  unfold Kept at regs
  have g1 := (connAccess e 1520 (by decide)).1
  have val1 := loc0.read (fun _ h g => e.stackApart _ (.inl g) (connWithin (s:=s) e.valid 1520 (by decide) h))
  have g2 := (e.stack 88 (by decide)).2
  have st1 := wrote st (p:=frame s+88) (v:=read n (ptr s+conn q+1520)) (fun _ h => .inl (by have key : frame s+88 = frame s+64+word 24 := (by unfold word; bv_omega); rw [key] at h; exact sub 24 (by decide) h))
  have im2 := loaded e (allChanges st1)
  have loc1 := wrote loc0 (p:=frame s+88) (v:=read n (ptr s+conn q+1520)) (fun _ h => sub 88 (by decide) h)
  have g3 := (connAccess e 1528 (by decide)).1
  have val3 := loc1.read (fun _ h g => e.stackApart _ (.inl g) (connWithin (s:=s) e.valid 1528 (by decide) h))
  have g4 := (e.stack 176 (by decide)).2
  have st2 := wrote st1 (p:=frame s+176) (v:=read n (ptr s+conn q+1528)) (fun _ h => .inl (by have key : frame s+176 = frame s+64+word 112 := (by unfold word; bv_omega); rw [key] at h; exact sub 112 (by decide) h))
  have im4 := loaded e (allChanges st2)
  have loc2 := wrote loc1 (p:=frame s+176) (v:=read n (ptr s+conn q+1528)) (fun _ h => sub 176 (by decide) h)
  have g5 := (connAccess e 1544 (by decide)).1
  have val5 := loc2.read (fun _ h g => e.stackApart _ (.inl g) (connWithin (s:=s) e.valid 1544 (by decide) h))
  have g6 := (e.stack 184 (by decide)).2
  have st3 := wrote st2 (p:=frame s+184) (v:=read n (ptr s+conn q+1544)) (fun _ h => .inl (by have key : frame s+184 = frame s+64+word 120 := (by unfold word; bv_omega); rw [key] at h; exact sub 120 (by decide) h))
  have im6 := loaded e (allChanges st3)
  have loc3 := wrote loc2 (p:=frame s+184) (v:=read n (ptr s+conn q+1544)) (fun _ h => sub 184 (by decide) h)
  have g7 := (connAccess e 1464 (by decide)).1
  have val7 := loc3.read (fun _ h g => e.stackApart _ (.inl g) (connWithin (s:=s) e.valid 1464 (by decide) h))
  have g8 := (e.stack 192 (by decide)).2
  have st4 := wrote st3 (p:=frame s+192) (v:=read n (ptr s+conn q+1464)) (fun _ h => .inl (by have key : frame s+192 = frame s+64+word 128 := (by unfold word; bv_omega); rw [key] at h; exact sub 128 (by decide) h))
  have im8 := loaded e (allChanges st4)
  have loc4 := wrote loc3 (p:=frame s+192) (v:=read n (ptr s+conn q+1464)) (fun _ h => sub 192 (by decide) h)
  have swap := show conn q + ptr s = ptr s + conn q from BitVec.add_comm _ _
  have swap2 := show ∀ k, conn q + (ptr s + k) = ptr s + (conn q + k) from fun _ => by bv_omega
  simp [word,read,write,ptr,arg,out,BitVec.add_assoc] at g1 val1 g2 im2 g3 val3 g4 im4 g5 val5 g6 im6 g7 val7 g8 im8 swap swap2 im h0 h3 h4
  let v := roll t fieldsPath
  have test : Located b t fieldsPath ∧ trace t fieldsPath = fieldsPath.map (event b s q) ∧
      (∀ o ∈ fieldsPath.map (event b s q), permits r o) ∧
      Live s v (b+400) ∧
      v.mem = (write (write (write (write m (frame s+88) (read n (ptr s+conn q+1520))) (frame s+176) (read n (ptr s+conn q+1528))) (frame s+184) (read n (ptr s+conn q+1544))) (frame s+192) (read n (ptr s+conn q+1464))) ∧ v.regs.rdi = ptr s ∧ v.regs.rcx = ptr s+slot q := by
    simp [v,fieldsPath,d.pc,d.running,d.sp,mem,g1,val1,g2,im2,g3,val3,g4,im4,g5,val5,g6,im6,g7,val7,g8,im8,swap,swap2,im,h0,h3,h4,live_iff,regs,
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
