import Proofs.StreamQueueX86_64Memory
namespace Libp2p.StreamQueue.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



def Fixed (s t : Cpu) := t.ms = none ∧ Kept s t
def ToAlloc (b : Word) (s t : Cpu) := Fixed s t ∧ t.rip = b-272 ∧
  ptr t = ptr s ∧ arg t = arg s ∧ t.regs.rsp = slot s ∧ t.mem = spill b s s.mem
def Resume (b : Word) (s t : Cpu) (q : Request) :=
  Fixed s t ∧ t.regs.rsp = frame s ∧ t.rip = b+143 ∧ t.regs.rax = status q ∧
  t.mem = result b s q ∧ Stable (owned s q) s.mem t.mem

@[simp] theorem sizeAt0 : (instructions[0]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt1 : (instructions[1]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt2 : (instructions[2]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt3 : (instructions[3]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt4 : (instructions[4]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt5 : (instructions[5]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt6 : (instructions[6]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt7 : (instructions[7]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt8 : (instructions[8]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt9 : (instructions[9]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt10 : (instructions[10]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt11 : (instructions[11]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt12 : (instructions[12]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt13 : (instructions[13]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt14 : (instructions[14]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt15 : (instructions[15]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt16 : (instructions[16]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt17 : (instructions[17]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt18 : (instructions[18]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt19 : (instructions[19]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt20 : (instructions[20]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt21 : (instructions[21]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt22 : (instructions[22]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt23 : (instructions[23]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt24 : (instructions[24]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt25 : (instructions[25]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt26 : (instructions[26]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt27 : (instructions[27]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt28 : (instructions[28]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt29 : (instructions[29]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt30 : (instructions[30]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt31 : (instructions[31]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt32 : (instructions[32]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt33 : (instructions[33]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt34 : (instructions[34]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt35 : (instructions[35]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt36 : (instructions[36]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt37 : (instructions[37]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt38 : (instructions[38]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt39 : (instructions[39]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt40 : (instructions[40]?.getD default).len = 1 := rfl

theorem first (e : Boundary r b s q) (h : q.count ≠ 0) :
    ∃ t, Segment r b s (firstTrace b s) t ∧ ToAlloc b s t := by
  let xs : List (Fin 41) := [0, 1, 2, 3, 4, 5, 6, 7]
  have nz := nonzero e.valid h
  change word q.count ≠ 0#64 at nz
  have im := loaded e (widenLocal (oneStable s))
  have im2 := loaded e (widenLocal (pairStable s))
  have im3 := loaded e (widenLocal (tripleStable s))
  simp [slot,frame,ptr,arg,src,pair,triple,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] at im im2 im3
  have val := e.data.count
  have free := e.allocPC
  have resume := e.donePC
  have ok := e.successPC
  have w0 := (e.stack 0 (by decide)).2
  have w1 := (e.stack 5 (by decide)).2
  have w2 := (e.stack 6 (by decide)).2
  have w3 := (e.stack 7 (by decide)).2
  have rd := e.countR
  simp [arg,ptr,slot,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc] at val free resume rd ok
  simp [slot,frame,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] at w0 w1 w2 w3
  have check : Located b s xs ∧ trace s xs = firstTrace b s ∧
      ToAlloc b s (roll s xs) := by
    simp [ToAlloc,Fixed,Kept,xs,roll,trace,Located,effect,load,store,callEffect,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      ShellSize.X86_64.trunc_quad,IdxDel.X86_64.zeroFlag,firstTrace,ptr,arg,startTrace,saveTrace,okTrace,src,triple,pair,slot,frame,spill,
      e.codeImage,e.entry,e.live,free,resume,ok,val,nz,im,im2,im3]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace s xs, permits r o := by
    rw [tr]
    simp [firstTrace,startTrace,saveTrace,okTrace,permits,slot,frame,arg,ptr,BitVec.sub_eq_add_neg,BitVec.add_assoc,rd,w0,w1,w2,w3]
  have run := loc.run e.code grant
  rw [tr] at run
  exact ⟨_,run,ready⟩

theorem empty (e : Boundary r b s q) (h : q.count = 0) :
    ∃ t, Segment r b s (emptyTrace b s) t ∧ Resume b s t q := by
  let xs : List (Fin 41) := [0, 1, 2, 3, 36, 37]
  have val := e.data.count
  have free := e.allocPC
  have resume := e.donePC
  have ok := e.successPC
  have w0 := (e.stack 0 (by decide)).2
  have w1 := (e.stack 5 (by decide)).2
  have w2 := (e.stack 6 (by decide)).2
  have w3 := (e.stack 7 (by decide)).2
  have rd := e.countR
  simp [arg,ptr,slot,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc] at val free resume rd ok
  simp [slot,frame,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] at w0 w1 w2 w3
  have check : Located b s xs ∧ trace s xs = emptyTrace b s ∧
      Fixed s (roll s xs) ∧ (roll s xs).regs.rsp = frame s ∧ (roll s xs).rip = b+143 ∧ (roll s xs).regs.rax = 0 ∧ (roll s xs).mem = s.mem := by
    simp [ToAlloc,Fixed,Kept,xs,roll,trace,Located,effect,load,store,callEffect,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      ShellSize.X86_64.trunc_quad,IdxDel.X86_64.zeroFlag,emptyTrace,ptr,arg,startTrace,saveTrace,okTrace,src,triple,pair,slot,frame,spill,
      e.codeImage,e.entry,e.live,free,resume,ok,val,h,word]
    rfl
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace s xs, permits r o := by
    rw [tr]
    simp [emptyTrace,startTrace,saveTrace,okTrace,permits,slot,frame,arg,ptr,BitVec.sub_eq_add_neg,BitVec.add_assoc,rd,w0,w1,w2,w3]
  have run := loc.run e.code grant
  rw [tr] at run
  obtain ⟨fix,sp,pc,zero,mem⟩ := ready
  refine ⟨_,run,fix,sp,pc,by simpa [status,h] using zero,?_⟩
  rw [mem,result,if_pos h]
  exact ⟨rfl,self _ _⟩

end Libp2p.StreamQueue.X86_64
