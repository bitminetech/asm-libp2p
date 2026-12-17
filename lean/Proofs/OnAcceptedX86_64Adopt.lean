import Proofs.HeapAllocX86_64Start
import Proofs.OnAcceptedX86_64Copy
namespace Libp2p.OnAccepted.X86_64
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




theorem sendAdopt (e : Boundary r b s q) (d : Live s t (b+197)) (mem : t.mem = configured b s q)
    (h : Stable (Rest s q) (ins s) (configured b s q)) (fits : 32 ≤ room q)
    (r0 : t.regs.rdi = ptr s) (r2 : t.regs.rdx = out s) (r4 : t.regs.r8 = word q.count) (r5 : t.regs.r9 = cursor (out s) q) (r7 : t.regs.r11 = q.token) (gen : t.regs.rsi = header q)
    (nz : offset q ≠ 0)
    (tab : read (configured b s q) (ptr s+1296) = word (OnAccepted.start q))
    (selected : read (configured b s q) (frame s+48) = offset q) :
    ∃ u, Part r b s q (adoptPath) t u ∧ Live s u (b+281) ∧ u.mem = adopt write (out s) q (configured b s q) := by
  have regs := d.regs
  unfold Kept at regs
  have size := (actionBounds e.valid).1
  have im := loaded e (allChanges h)
  have ca : canonical (b+281#64) = true := e.cExit
  have fixed : 1296+8 ≤ q.allocation.heap.extent := by
    have := e.valid.allocation.heap.start
    unfold HeapAlloc.Request.extent
    omega
  have readTable := (e.stateRights 1296 fixed).1
  have slot := (e.stack 48 (by decide)).1
  have pack := encode e.valid nz
  unfold Handle.machineValue at pack
  have w0 := (rights e 0 (by omega))
  have h0 := publishWord e h 0 (by omega) 32
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at h0
  have i0 := loaded e (allChanges h0)
  have w1 := (rights e 8 (by omega))
  have h1 := publishWord e h0 8 (by omega) 2
  have i1 := loaded e (allChanges h1)
  have w2 := (rights e 16 (by omega))
  have h2 := publishWord e h1 16 (by omega) q.token
  have i2 := loaded e (allChanges h2)
  have w3 := (rights e 24 (by omega))
  have h3 := publishWord e h2 24 (by omega) (handle q)
  have i3 := loaded e (allChanges h3)
  have wc := (e.actions 16 (by omega)).2
  have endImage := loaded e (allChanges (adoptSafe e h fits))

  simp [adopt,word,read,write,ptr,arg,out,link,BitVec.add_assoc] at im r0 r2 r4 r5 r7 ca gen tab selected readTable slot pack w0 i0 w1 i1 w2 i2 w3 i3 wc endImage
  let path := adoptPath
  have test : Located b t path ∧
      trace t path = path.map (event b s q) ∧
      (∀ o ∈ path.map (event b s q), permits r o) ∧
      Live s (roll t path) (b+281) ∧ (roll t path).mem = adopt write (out s) q (configured b s q) := by
    simp [path,adoptPath,live_iff,d.pc,d.running,d.sp,mem,ptr,arg,out,link,word,regs,
      im,r0,r2,r4,r5,r7,ca,gen,tab,selected,readTable,slot,pack,w0,i0,w1,i1,w2,i2,w3,i3,wc,endImage,adopt,shifted,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t path,?_,rest⟩
  unfold Part
  rw [← show trace t (adoptPath) = _ from tr]
  exact loc.run e.code (tr.symm ▸ ok)


end Libp2p.OnAccepted.X86_64
