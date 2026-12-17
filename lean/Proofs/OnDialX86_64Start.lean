import Proofs.HeapAllocX86_64Memory
import Proofs.OnDialX86_64Memory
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



theorem live_iff {pc : Word} : Live s t pc ↔
    t.rip = pc ∧ t.ms = none ∧ t.regs.rsp = frame s ∧ Kept s t :=
  ⟨fun h => ⟨h.pc,h.running,h.sp,h.regs⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

theorem start (e : Boundary r b s q) :
    ∃ u, Part r b s q startPath s u ∧ u.rip = b+74960 ∧ u.ms = none ∧ u.regs.rsp = link s ∧ Kept s u ∧
      u.mem = write (prepared s q) (link s) (b+58) ∧ ptr u = ptr s ∧ arg u = frame s+32 ∧ out u = frame s+48 := by
  have i1 := localImage e (low s)
  have i2 := localImage e (two s)
  have w0 := (e.stack 0 (by decide)).2
  have w1 := (e.stack 8 (by decide)).2
  have i3 := localImage e (insAll s)
  have i4 := localImage e (wrote (insAll s) (p:=frame s+32) (v:=q.allocation.flags) (fun _ h => sub 32 (by decide) h))
  have i5 := localImage e (wrote (wrote (insAll s) (p:=frame s+32) (v:=q.allocation.flags)
    (fun _ h => sub 32 (by decide) h)) (p:=frame s+40) (v:=q.allocation.now) (fun _ h => sub 40 (by decide) h))
  have hflag : (q.transport <<< 10) + 1 = q.allocation.flags := e.valid.outbound.symm
  have readMode : read (ins s) (arg s+112) = q.transport := by
    exact ((insAll s).read (fun _ g h => (e.separate _ (.inl (.inl h))).2.1 (sub 112 (by decide) g))).trans e.fields.transport
  have modeR := e.eventR 112 (by decide)
  have hv : read (ins s) (clock s) = q.allocation.now := by
    exact ((insAll s).read (fun _ g h => e.clockApart _ (.inl (.inl h)) g)).trans e.fields.time
  have hr := e.clockR
  have w2 := (e.stack 16 (by decide)).2
  have w3 := (e.stack 32 (by decide)).2
  have w4 := (e.stack 40 (by decide)).2
  have w5 := e.linkW
  simp [link,frame,word,read,write,ptr,arg,out,clock,saved,ins,BitVec.add_assoc] at i1 i2 i3 i4 i5 w0 w1 w2 w3 w4 w5 hr hv readMode modeR
  let v := roll s startPath
  have test : Located b s startPath ∧ trace s startPath = startPath.map (event b s q) ∧
      (∀ o ∈ startPath.map (event b s q), permits r o) ∧
      v.rip = b+74960 ∧ v.ms = none ∧ v.regs.rsp = link s ∧ Kept s v ∧
      v.mem = write (prepared s q) (link s) (b+58) ∧ ptr v = ptr s ∧ arg v = frame s+32 ∧ out v = frame s+48 := by
    simp [v,frame,startPath,saved,ins,prepared,flag,clock,i1,i2,i3,i4,i5,w0,w1,w2,w3,w4,w5,hr,hv,readMode,modeR,hflag,BitVec.add_comm 1#64 (q.transport <<< 10),e.cNew,
      event,eventAt,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word]
    simp only [e.valid.outbound,flags] at i4 i5 ⊢
    exact ⟨⟨i4,i5,e.cNew⟩,rfl⟩
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨v,?_,rest⟩
  unfold Part AtIndex
  rw [← tr]
  exact loc.run e.code (tr.symm ▸ ok)

end Libp2p.OnDial.X86_64
