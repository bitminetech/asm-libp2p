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



theorem stepLinks (e : Boundary r b s q) (d : Live s t (b+400))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m)
    (nz : slot q ≠ 0) (loc0 : Stable (localBytes s) n m) (h0 : t.regs.rdi = ptr s) (h3 : t.regs.rcx = ptr s+slot q) :
    ∃ v, Part r b s q linksPath t v ∧ Live s v (if read n (ptr s+slot q+112) = -1 then (b+519) else (b+494)) ∧
      v.mem = (write (write (write (write (write (write m (frame s+128) (read n (ptr s+slot q+24))) (frame s+136) (read n (ptr s+slot q+96))) (frame s+144) (read n (ptr s+slot q+104))) (frame s+152) ((read n (ptr s+slot q) <<< 32) >>> 32)) (frame s+160) (read n (ptr s+slot q+112))) (frame s+168) (-1)) ∧ v.regs.rdi = ptr s ∧ v.regs.r9 = read n (ptr s+slot q+112) ∧ v.regs.r11 = 0 := by
  have im := loaded e (allChanges st)
  have regs := d.regs
  unfold Kept at regs
  have g1 := (slotAccess e nz 24 (by decide)).1
  have val1 := loc0.read (fun _ h g => e.stackApart _ (.inl g) (slotWithin (s:=s) e.valid nz 24 (by decide) h))
  have g2 := (e.stack 128 (by decide)).2
  have st1 := wrote st (p:=frame s+128) (v:=read n (ptr s+slot q+24)) (fun _ h => .inl (by have key : frame s+128 = frame s+64+word 64 := (by unfold word; bv_omega); rw [key] at h; exact sub 64 (by decide) h))
  have im2 := loaded e (allChanges st1)
  have loc1 := wrote loc0 (p:=frame s+128) (v:=read n (ptr s+slot q+24)) (fun _ h => sub 128 (by decide) h)
  have g3 := (slotAccess e nz 96 (by decide)).1
  have val3 := loc1.read (fun _ h g => e.stackApart _ (.inl g) (slotWithin (s:=s) e.valid nz 96 (by decide) h))
  have g4 := (e.stack 136 (by decide)).2
  have st2 := wrote st1 (p:=frame s+136) (v:=read n (ptr s+slot q+96)) (fun _ h => .inl (by have key : frame s+136 = frame s+64+word 72 := (by unfold word; bv_omega); rw [key] at h; exact sub 72 (by decide) h))
  have im4 := loaded e (allChanges st2)
  have loc2 := wrote loc1 (p:=frame s+136) (v:=read n (ptr s+slot q+96)) (fun _ h => sub 136 (by decide) h)
  have g5 := (slotAccess e nz 104 (by decide)).1
  have val5 := loc2.read (fun _ h g => e.stackApart _ (.inl g) (slotWithin (s:=s) e.valid nz 104 (by decide) h))
  have g6 := (e.stack 144 (by decide)).2
  have st3 := wrote st2 (p:=frame s+144) (v:=read n (ptr s+slot q+104)) (fun _ h => .inl (by have key : frame s+144 = frame s+64+word 80 := (by unfold word; bv_omega); rw [key] at h; exact sub 80 (by decide) h))
  have im6 := loaded e (allChanges st3)
  have loc3 := wrote loc2 (p:=frame s+144) (v:=read n (ptr s+slot q+104)) (fun _ h => sub 144 (by decide) h)
  have g7 := (slotAccess e nz 0 (by decide)).1
  have val7 := loc3.read (fun _ h g => e.stackApart _ (.inl g) (slotWithin (s:=s) e.valid nz 0 (by decide) h))
  have g8 := (e.stack 152 (by decide)).2
  have st4 := wrote st3 (p:=frame s+152) (v:=(read n (ptr s+slot q) <<< 32) >>> 32) (fun _ h => .inl (by have key : frame s+152 = frame s+64+word 88 := (by unfold word; bv_omega); rw [key] at h; exact sub 88 (by decide) h))
  have im8 := loaded e (allChanges st4)
  have loc4 := wrote loc3 (p:=frame s+152) (v:=(read n (ptr s+slot q) <<< 32) >>> 32) (fun _ h => sub 152 (by decide) h)
  have g9 := (slotAccess e nz 112 (by decide)).1
  have val9 := loc4.read (fun _ h g => e.stackApart _ (.inl g) (slotWithin (s:=s) e.valid nz 112 (by decide) h))
  have g10 := (e.stack 160 (by decide)).2
  have st5 := wrote st4 (p:=frame s+160) (v:=read n (ptr s+slot q+112)) (fun _ h => .inl (by have key : frame s+160 = frame s+64+word 96 := (by unfold word; bv_omega); rw [key] at h; exact sub 96 (by decide) h))
  have im10 := loaded e (allChanges st5)
  have loc5 := wrote loc4 (p:=frame s+160) (v:=read n (ptr s+slot q+112)) (fun _ h => sub 160 (by decide) h)
  have g11 := (e.stack 168 (by decide)).2
  have st6 := wrote st5 (p:=frame s+168) (v:=-1) (fun _ h => .inl (by have key : frame s+168 = frame s+64+word 104 := (by unfold word; bv_omega); rw [key] at h; exact sub 104 (by decide) h))
  have im11 := loaded e (allChanges st6)
  have loc6 := wrote loc5 (p:=frame s+168) (v:=-1) (fun _ h => sub 168 (by decide) h)
  have ca : canonical (b+519#64) = true := e.branches 519 (by decide)
  simp [word,read,write,ptr,arg,out,BitVec.add_assoc] at g1 val1 g2 im2 g3 val3 g4 im4 g5 val5 g6 im6 g7 val7 g8 im8 g9 val9 g10 im10 g11 im11 ca im h0 h3
  let v := roll t linksPath
  have test : Located b t linksPath ∧ trace t linksPath = linksPath.map (event b s q) ∧
      (∀ o ∈ linksPath.map (event b s q), permits r o) ∧
      Live s v (if read n (ptr s+slot q+112) = -1 then (b+519) else (b+494)) ∧
      v.mem = (write (write (write (write (write (write m (frame s+128) (read n (ptr s+slot q+24))) (frame s+136) (read n (ptr s+slot q+96))) (frame s+144) (read n (ptr s+slot q+104))) (frame s+152) ((read n (ptr s+slot q) <<< 32) >>> 32)) (frame s+160) (read n (ptr s+slot q+112))) (frame s+168) (-1)) ∧ v.regs.rdi = ptr s ∧ v.regs.r9 = read n (ptr s+slot q+112) ∧ v.regs.r11 = 0 := by
    by_cases hz : read n (ptr s+slot q+112) = 18446744073709551615#64 <;> simp [read,ptr,BitVec.add_assoc] at hz <;> (try simp only [hz] at im10 g11 im11) <;> simp [v,linksPath,d.pc,d.running,d.sp,mem,g1,val1,g2,im2,g3,val3,g4,im4,g5,val5,g6,im6,g7,val7,g8,im8,g9,val9,g10,im10,g11,im11,ca,im,h0,h3,live_iff,regs,hz,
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
