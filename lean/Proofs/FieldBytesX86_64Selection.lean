import Proofs.FieldBytesX86_64Invariant
namespace Libp2p.FieldBytes.X86_64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



def EndReady (b : Word) (s t : Cpu) (q : Request) (o : Slice) :=
  Frame s t q ∧ t.rip = b+388 ∧
  t.regs.rcx = o.start ∧ t.regs.r8 = o.length ∧ t.mem = s.mem ∧ Kept s t

def After (b : Word) (s t : Cpu) (q : Request) (o : Response) : Option Slice → Prop
  | none => Inv b s t q o.next.toNat (.scan 0 0 0)
  | some v => EndReady b s t q v

def SelectCheck (r : Rights) (b : Word) (s t : Cpu) (q : Request) (o : Response)
    (d : Decision) (v : Option Slice) :=
  let xs := decidePath d
  Located b t xs ∧ trace t xs = xs.map (event b s q 0) ∧
  (∀ x ∈ xs.map (event b s q 0), permits r x) ∧
  After b s (roll t xs) q o v

def RestartReady (b : Word) (s t : Cpu) (q : Request) (o : Response) :=
  Frame s t q ∧ t.rip = b+369 ∧ t.regs.rdx = o.next ∧ t.regs.r10 = word q.input.length ∧
  t.regs.r11 = 0 ∧ t.mem = s.mem ∧ Kept s t

theorem at92 (t : Cpu) (pc : t.rip = b+369) (ok : canonical (b+34#64) = true) :
    restart t = t.setRip (b+34) := by

  simp [restart,Cpu.setRipChecked,Cpu.setRip,pc,BitVec.add_assoc,ok]

theorem resumeScan {o : Response} (e : Boundary r b s q)
    (inv : RestartReady b s t q o) :
    ∃ u, Segment r b t ([92,7,8].map (event b s q 0)) u ∧ After b s u q o none := by
  obtain ⟨⟨live,stack,src,io⟩,pc,idx,len,key,mem,kept⟩ := inv
  obtain ⟨rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx⟩ := kept
  have ok : canonical (b+34) = true := e.targets 34 (by decide)
  have one : Located b t [92] := by simp [Located,offsets,pc,live,mem,e.codeImage]
  have obs : trace t [92] = [event b s q 0 92] := by
    simp [trace,observationAt,event,pc,offsets,word]
  have first := one.run e.code (by simp [obs,event,permits])
  rw [obs] at first
  have just : roll t [92] = restart t := by rw [roll,roll,effect,if_neg (by decide),if_pos (by decide)]
  rw [just,at92 t pc ok] at first
  let y := t.setRip (b+34)
  have check : Located b y [7,8] ∧ trace y [7,8] = [7,8].map (event b s q 0) ∧
      After b s (roll y [7,8]) q o none := by
    simp [ptr,arg,word,read,write,BitVec.add_assoc] at live stack src io pc idx len key mem rbx rbp r12 r13 r14 r15 fs gs xmm mxcsr mmx ok
    simp [Begin,startPath,Inv,Frame,AtStage,Check,blockTrace,path,event,trace,Located,roll,Kept,
      effect,load,store,permits,observationAt,instructions,sites,offsets,
      OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,OnStreamClose.X86_64.zero,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,below,unequal,
      ShellSize.X86_64.trunc_quad,aboveEq,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 2#64 = 2#64 by decide),
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,byteLoad,VarintGet.X86_64.shifted_regs,VarintGet.X86_64.shiftAmount,shiftKeeps,shiftKeeps9,shifted9_regs,back,
      After,y,live,stack,src,io,pc,idx,len,key,mem,rbx,rbp,r12,r13,r14,r15,fs,gs,xmm,mxcsr,mmx,ok]
  obtain ⟨loc,tr,done⟩ := check
  have run := loc.run e.code (by rw [tr];simp [permits,event])
  rw [tr] at run
  exact ⟨_,first.append run,done⟩

end Libp2p.FieldBytes.X86_64
