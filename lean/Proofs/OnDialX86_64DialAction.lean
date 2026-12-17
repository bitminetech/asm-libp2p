import Proofs.OnDialX86_64Small
import Proofs.HeapAllocX86_64Start
import Proofs.OnDialX86_64TCP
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




theorem sendDial (e : Boundary r b s q) (d : Live s t (b+261)) (mem : t.mem = configured b s q)
    (h : Stable (Rest s q) (ins s) (configured b s q)) (fits : 56 ≤ room q)
    (r0 : t.regs.rdi = ptr s) (r2 : t.regs.rdx = out s) (r4 : t.regs.r8 = word q.count) (r5 : t.regs.r9 = cursor (out s) q) (gen : t.regs.rsi = header q)
    (nz : offset q ≠ 0)
    (tab : read (configured b s q) (ptr s+1296) = word (OnDial.start q))
    (selected : read (configured b s q) (frame s+48) = offset q) :
    ∃ u, Part r b s q (dialPath) t u ∧ Live s u (b+378) ∧ u.mem = dial write (out s) q (configured b s q) := by
  have regs := d.regs
  unfold Kept at regs
  have size := (actionBounds e.valid).1
  have im := loaded e (allChanges h)
  have ca : canonical (b+378#64) = true := e.cExit
  have fixed : 1296+8 ≤ q.allocation.heap.extent := by
    have := e.valid.allocation.heap.start
    unfold HeapAlloc.Request.extent
    omega
  have readTable := (e.stateRights 1296 fixed).1
  have slot := (e.stack 48 (by decide)).1
  have pack := encode e.valid nz
  unfold Handle.machineValue at pack
  have w0 := rights e 0 (by omega)
  have h0 := publishWord e h 0 (by omega) 56
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at h0
  have i0 := loaded e (allChanges h0)
  have w1 := rights e 8 (by omega)
  have h1 := publishWord e h0 8 (by omega) 1
  have i1 := loaded e (allChanges h1)
  have w2 := rights e 16 (by omega)
  have h2 := publishWord e h1 16 (by omega) (handle q)
  have i2 := loaded e (allChanges h2)
  have rd := (e.stack 8 (by decide)).1
  have argVal := keep8 e h2
  have g3 := e.eventR 24 (by decide)
  have a3 := (eventRead e h2 24 (by decide)).trans e.fields.addr0
  have w3 := rights e 24 (by omega)
  have h3 := publishWord e h2 24 (by omega) q.addr0
  have i3 := loaded e (allChanges h3)
  have g4 := e.eventR 32 (by decide)
  have a4 := (eventRead e h3 32 (by decide)).trans e.fields.addr1
  have w4 := rights e 32 (by omega)
  have h4 := publishWord e h3 32 (by omega) q.addr1
  have i4 := loaded e (allChanges h4)
  have g5 := e.eventR 40 (by decide)
  have a5 := (eventRead e h4 40 (by decide)).trans e.fields.addr2
  have w5 := rights e 40 (by omega)
  have h5 := publishWord e h4 40 (by omega) q.addr2
  have i5 := loaded e (allChanges h5)
  have g6 := e.eventR 48 (by decide)
  have a6 := (eventRead e h5 48 (by decide)).trans e.fields.addr3
  have w6 := rights e 48 (by omega)
  have h6 := publishWord e h5 48 (by omega) q.addr3
  have i6 := loaded e (allChanges h6)
  have wc := (e.actions 16 (by omega)).2
  have last := loaded e (allChanges (dialSafe e h fits))

  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im r0 r2 r4 r5 ca gen tab selected readTable slot pack w0 i0 w1 i1 w2 i2 rd argVal g3 a3 w3 i3 g4 a4 w4 i4 g5 a5 w5 i5 g6 a6 w6 i6 wc last
  let path := dialPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+378) ∧ (roll t path).mem = dial write (out s) q (configured b s q) := by
    simp [path,dialPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,r0,r2,r4,r5,ca,gen,tab,selected,readTable,slot,pack,w0,i0,w1,i1,w2,i2,rd,argVal,g3,a3,w3,i3,g4,a4,w4,i4,g5,a5,w5,i5,g6,a6,w6,i6,wc,last,dial,shifted,
      event,eventAt,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
    exact last
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part AtIndex
  rw [← show trace t (dialPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.OnDial.X86_64
