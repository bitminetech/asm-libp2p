import Proofs.HeapAllocX86_64Memory
import Proofs.OnOpenStreamX86_64Ranges
namespace Libp2p.OnOpenStream.X86_64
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

theorem stepSubmit (e : Boundary r b s q) (d : Live s t (b+258))
    (mem : t.mem = m) (st : Stable (Rest s q) (spilled s) m)
    (sel : selected q) (c : read m (frame s+64) = conn q) (l : read m (frame s+72) = allocation q) (n : read m (frame s+80) = word q.count)  :
    ∃ v, Part r b s q submitPath t v ∧
      v.rip = (b+9776) ∧ v.ms = none ∧ v.regs.rsp = link s ∧ Kept s v ∧ v.mem = (write (pack s q.stream m) (link s) (b+337)) ∧ v.regs.rdi = ptr s ∧ v.regs.rsi = frame s+88 ∧ v.regs.rdx = frame s+128 := by
  have im := loaded e (allChanges st)
  have regs := d.regs
  unfold Kept at regs
  have callpc := e.cAttempt
  have linkW := e.linkW
  have grant48 := (e.stack 64 (by decide)).1
  have grant72 := (e.stack 88 (by decide)).2
  have st1 := packet st (conn q) 32 (by decide)
  have im1 := loaded e (allChanges st1)
  have grant80 := (e.stack 96 (by decide)).2
  have st2 := packet st1 (3) 40 (by decide)
  have im2 := loaded e (allChanges st2)
  have grant24 := (e.stack 40 (by decide)).1
  have read24 := keep40 e st2
  have eventR := (e.inputR 24 (by omega))
  have eventVal := (headerRead e st2 24 (by omega)).trans e.fields.tag
  have grant88 := (e.stack 104 (by decide)).2
  have st3 := packet st2 (q.tag) 48 (by decide)
  have im3 := loaded e (allChanges st3)
  have grant56 := (e.stack 72 (by decide)).1
  have read560 := readLater (a:=frame s) (m:=m) 72 88 (by decide) (by decide) (conn q)
  have read561 := readLater (a:=frame s) (m:=(write m (frame s+88) (conn q))) 72 96 (by decide) (by decide) (3)
  have read562 := readLater (a:=frame s) (m:=(write (write m (frame s+88) (conn q)) (frame s+96) (3))) 72 104 (by decide) (by decide) (q.tag)
  have grant96 := (e.stack 112 (by decide)).2
  have st4 := packet st3 (allocation q) 56 (by decide)
  have im4 := loaded e (allChanges st4)
  have grant64 := (e.stack 80 (by decide)).1
  have read640 := readLater (a:=frame s) (m:=m) 80 88 (by decide) (by decide) (conn q)
  have read641 := readLater (a:=frame s) (m:=(write m (frame s+88) (conn q))) 80 96 (by decide) (by decide) (3)
  have read642 := readLater (a:=frame s) (m:=(write (write m (frame s+88) (conn q)) (frame s+96) (3))) 80 104 (by decide) (by decide) (q.tag)
  have read643 := readLater (a:=frame s) (m:=(write (write (write m (frame s+88) (conn q)) (frame s+96) (3)) (frame s+104) (q.tag))) 80 112 (by decide) (by decide) (allocation q)
  have grant104 := (e.stack 120 (by decide)).2
  have st5 := packet st4 (word q.count) 64 (by decide)
  have im5 := loaded e (allChanges st5)
  have grant16 := (e.stack 32 (by decide)).1
  have read16 := keep32 e st5
  obtain ⟨_,tgt,tg,ls,ct⟩ := e.valid.app sel
  simp [conn,word,read,write,ptr,arg,out,BitVec.add_assoc,link,BitVec.sub_eq_add_neg] at grant48 c grant72 im1 grant80 im2 grant24 read24 eventR eventVal grant88 im3 grant56 l read560 read561 read562 grant96 im4 grant64 n read640 read641 read642 read643 grant104 im5 grant16 read16 tgt tg ls ct callpc linkW im
  let v := roll t submitPath
  have test : Located b t submitPath ∧ trace t submitPath = submitPath.map (event b s q) ∧
      (∀ o ∈ submitPath.map (event b s q), permits r o) ∧
      v.rip = (b+9776) ∧ v.ms = none ∧ v.regs.rsp = link s ∧ Kept s v ∧ v.mem = (write (pack s q.stream m) (link s) (b+337)) ∧ v.regs.rdi = ptr s ∧ v.regs.rsi = frame s+88 ∧ v.regs.rdx = frame s+128 := by
    simp [v,submitPath,d.pc,d.running,d.sp,mem,grant48,c,grant72,im1,grant80,im2,grant24,read24,eventR,eventVal,grant88,im3,grant56,l,read560,read561,read562,grant96,im4,grant64,n,read640,read641,read642,read643,grant104,im5,grant16,read16,tgt,tg,ls,ct,callpc,linkW,im,live_iff,regs,BitVec.sub_eq_add_neg,pack,conn,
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

end Libp2p.OnOpenStream.X86_64
