import Proofs.CtlIdontwantX86_64Flow
namespace Libp2p.CtlIdontwant.X86_64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 9500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}

open SeenFind (AtByte)
variable {left head : Word} {o : Response}

theorem spendBudget (e : Boundary r b s q)
    (h : Pending b s t q m 402 o.next o.value o.length)
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment r b t (phase b s q spendPath) u ∧ Pending b s u q (write m (arg s+32) (left-1)) 414 o.next o.value o.length := by
  apply runPhase e (xs:=spendPath)
  obtain ⟨last,⟨live,stack,src,io⟩,pc,idx,value,len,mem,kept⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have rd : read m (arg s+32) = left := z.budget
  have rdOk : r.read (arg s+32) 8 := (e.headerR 4 (by decide))
  have wr : r.write (arg s+32) 8 := (e.headerW 4 (by decide))
  have updated : ImageLoaded b (write m (arg s+32) (left-1)) := loaded e (z.spend (laws e)).safe
  have imageNow : ImageLoaded b m := loaded e z.safe
  simp [ptr,arg,ring,word,storage,source,read,write,BitVec.add_assoc] at rd rdOk wr updated last live stack src io pc idx value len mem rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx
  simp [Inv,Frame,AtStage,blockTrace,path,event,trace,Located,roll,Kept,
      effect,load,store,permits,observationAt,instructions,sites,offsets,
      OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,OnStreamClose.X86_64.zero,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,below,unequal,
      ShellSize.X86_64.trunc_quad,aboveEq,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 2#64 = 2#64 by decide),
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,byteLoad,VarintGet.X86_64.shifted_regs,VarintGet.X86_64.shiftAmount,shiftKeeps,shiftKeeps9,shifted9_regs,back,
      phase,spendPath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,Header,imageNow,rd,rdOk,wr,updated,last,live,stack,src,io,pc,idx,value,len,mem,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx]

def RestartReady (v : Word) (b : Word) (s t : Cpu) (q : Request) (o : Response) :=
  t.regs.rax = v ∧ Frame s t q ∧ t.rip = b+524 ∧ t.regs.rdx = o.next ∧ t.regs.r10 = word q.input.length ∧
  t.regs.r11 = 0 ∧ t.mem = s.mem ∧ Kept s t

theorem at130 (t : Cpu) (pc : t.rip = b+524) (ok : canonical (b+90#64) = true) :
    restart t = t.setRip (b+90) := by

  simp [restart,Cpu.setRipChecked,Cpu.setRip,pc,BitVec.add_assoc,ok]

theorem resumeScan {v : Word} {o : Response} (e : Reader r b s q)
    (inv : RestartReady v b s t q o) :
    ∃ u, Segment r b t ([130,20,21].map (event b s q 0)) u ∧ Inv v b s u q o.next.toNat (.scan 0 0 0) := by
  obtain ⟨lastVal,⟨live,stack,src,io⟩,pc,idx,len,key,mem,kept⟩ := inv
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have ok : canonical (b+90) = true := e.targets 90 (by decide)
  have one : Located b t [130] := by simp [Located,offsets,pc,live,mem,e.codeImage]
  have obs : trace t [130] = [event b s q 0 130] := by
    simp [trace,observationAt,event,pc,offsets,word]
  have first := one.run e.code (by simp [obs,event,permits])
  rw [obs] at first
  have just : roll t [130] = restart t := by rw [roll,roll,effect,if_neg (by decide),if_pos (by decide)]
  rw [just,at130 t pc ok] at first
  let y := t.setRip (b+90)
  have check : Located b y [20,21] ∧ trace y [20,21] = [20,21].map (event b s q 0) ∧
      Inv v b s (roll y [20,21]) q o.next.toNat (.scan 0 0 0) := by
    simp [ptr,arg,word,read,write,BitVec.add_assoc] at live stack src io pc idx len key mem rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx ok
    simp [Inv,Frame,AtStage,Check,blockTrace,path,event,trace,Located,roll,Kept,
      effect,load,store,permits,observationAt,instructions,sites,offsets,
      OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,OnStreamClose.X86_64.zero,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,below,unequal,
      ShellSize.X86_64.trunc_quad,aboveEq,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 2#64 = 2#64 by decide),
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,byteLoad,VarintGet.X86_64.shifted_regs,VarintGet.X86_64.shiftAmount,shiftKeeps,shiftKeeps9,shifted9_regs,back,
      y,lastVal,live,stack,src,io,pc,idx,len,key,mem,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx,ok]
  obtain ⟨loc,tr,done⟩ := check
  have run := loc.run e.code (by rw [tr];simp [permits,event])
  rw [tr] at run
  exact ⟨_,first.append run,done⟩

theorem beforeJump (e : Boundary r b s q)
    (h : Waiting b s t q m 513 o.next)
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment r b t (phase b s q [128,129]) u ∧ RestartReady (ring s) b {s with mem := m} u q o := by
  apply runPhase e (xs:=[128,129])
  obtain ⟨last,⟨live,stack,src,io⟩,pc,idx,mem,kept⟩ := h
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have rd : read m (arg s+8) = word q.input.length := z.size
  have rdOk : r.read (arg s+8) 8 := (e.headerR 1 (by decide))
  have ok90 : canonical (b+90) = true := e.targets _ (by decide)
  have imageNow : ImageLoaded b m := loaded e z.safe
  simp [ptr,arg,ring,word,storage,source,read,write,BitVec.add_assoc] at rd rdOk ok90 last live stack src io pc idx mem rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx
  simp [Inv,Frame,AtStage,blockTrace,path,event,trace,Located,roll,Kept,
      effect,load,store,permits,observationAt,instructions,sites,offsets,
      OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,OnStreamClose.X86_64.zero,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,below,unequal,
      ShellSize.X86_64.trunc_quad,aboveEq,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 2#64 = 2#64 by decide),
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,byteLoad,VarintGet.X86_64.shifted_regs,VarintGet.X86_64.shiftAmount,shiftKeeps,shiftKeeps9,shifted9_regs,back,
      RestartReady,phase,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,Header,imageNow,rd,rdOk,ok90,last,live,stack,src,io,pc,idx,mem,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx]


theorem restartScan (e : Boundary r b s q)
    (h : Waiting b s t q m 513 o.next)
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment r b t (phase b s q reloadPath) u ∧ Inv (ring s) b {s with mem := m} u q o.next.toNat (.scan 0 0 0) := by
  obtain ⟨v,first,mid⟩ := beforeJump (o:=o) e h z
  obtain ⟨u,tail,fin⟩ := resumeScan (reader e z) mid
  exact ⟨u,first.append tail,fin⟩

end Libp2p.CtlIdontwant.X86_64
