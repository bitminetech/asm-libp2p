import Proofs.McDropTailX86_64Memory
namespace Libp2p.McDropTail.X86_64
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
def ToFree (b : Word) (s t : Cpu) := Fixed s t ∧ t.rip = b-50816 ∧
  ptr t = ptr s ∧ arg t = arg s ∧ t.regs.rsp = slot s ∧ t.mem = spill b s s.mem
def Resume (b : Word) (s t : Cpu) (q : Request) :=
  Fixed s t ∧ t.regs.rsp = frame s ∧ t.rip = b+97 ∧ t.regs.rax = 0 ∧
  t.mem = result b s q ∧ Stable (owned s q) s.mem t.mem

@[simp] theorem sizeAt0 : (instructions[0]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt1 : (instructions[1]?.getD default).len = 7 := rfl
@[simp] theorem sizeAt2 : (instructions[2]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt3 : (instructions[3]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt4 : (instructions[4]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt5 : (instructions[5]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt6 : (instructions[6]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt7 : (instructions[7]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt8 : (instructions[8]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt9 : (instructions[9]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt10 : (instructions[10]?.getD default).len = 9 := rfl
@[simp] theorem sizeAt11 : (instructions[11]?.getD default).len = 7 := rfl
@[simp] theorem sizeAt12 : (instructions[12]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt13 : (instructions[13]?.getD default).len = 7 := rfl
@[simp] theorem sizeAt14 : (instructions[14]?.getD default).len = 7 := rfl
@[simp] theorem sizeAt15 : (instructions[15]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt16 : (instructions[16]?.getD default).len = 7 := rfl
@[simp] theorem sizeAt17 : (instructions[17]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt18 : (instructions[18]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt19 : (instructions[19]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt20 : (instructions[20]?.getD default).len = 1 := rfl

theorem first (e : Boundary r b s q) (h : q.used ≠ 0) :
    ∃ t, Segment r b s (firstTrace b s) t ∧ ToFree b s t := by
  let xs : List (Fin 21) := [0, 1, 2, 3, 4, 5, 6]
  have nz := (countFacts e.valid h).1
  have st1 := localWord (s:=s) (self _ _) (j:=40) (by decide) (ptr s)
  have st2 := localWord st1 (j:=48) (by decide) (arg s)
  have im := loaded e (widenLocal st1)
  have im2 := loaded e (widenLocal st2)
  simp [slot,frame,ptr,arg,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] at im im2
  have val := e.data.1
  have free := e.freePC
  have resume := e.afterDel
  have w0 := (e.stack 0 (by decide)).2
  have w1 := (e.stack 5 (by decide)).2
  have w2 := (e.stack 6 (by decide)).2
  have rd := e.counter
  simp [count,ptr,slot,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc] at val free resume rd
  simp [slot,frame,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] at w0 w1 w2
  have check : Located b s xs ∧ trace s xs = firstTrace b s ∧
      ToFree b s (roll s xs) := by
    simp [ToFree,Fixed,Kept,xs,roll,trace,Located,effect,load,store,callEffect,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      ShellSize.X86_64.trunc_quad,IdxDel.X86_64.zeroFlag,firstTrace,ptr,arg,count,slot,frame,spill,
      e.codeImage,e.entry,e.live,free,resume,val,nz,im,im2]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace s xs, permits r o := by
    rw [tr]
    simp [firstTrace,permits,slot,frame,count,ptr,BitVec.sub_eq_add_neg,BitVec.add_assoc,rd,w0,w1,w2]
  have run := loc.run e.code grant
  rw [tr] at run
  exact ⟨_,run,ready⟩

theorem empty (e : Boundary r b s q) (h : q.used = 0) :
    ∃ t, Segment r b s (emptyTrace b s) t ∧ Resume b s t q := by
  let xs : List (Fin 21) := [0, 1, 2, 3]
  have val := e.data.1
  have free := e.freePC
  have resume := e.afterDel
  have w0 := (e.stack 0 (by decide)).2
  have w1 := (e.stack 5 (by decide)).2
  have w2 := (e.stack 6 (by decide)).2
  have rd := e.counter
  simp [count,ptr,slot,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc] at val free resume rd
  simp [slot,frame,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] at w0 w1 w2
  have check : Located b s xs ∧ trace s xs = emptyTrace b s ∧
      Fixed s (roll s xs) ∧ (roll s xs).regs.rsp = frame s ∧ (roll s xs).rip = b+97 ∧ (roll s xs).regs.rax = 0 ∧ (roll s xs).mem = s.mem := by
    simp [ToFree,Fixed,Kept,xs,roll,trace,Located,effect,load,store,callEffect,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      ShellSize.X86_64.trunc_quad,IdxDel.X86_64.zeroFlag,emptyTrace,ptr,arg,count,slot,frame,spill,
      e.codeImage,e.entry,e.live,free,resume,val,h,word]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace s xs, permits r o := by
    rw [tr]
    simp [emptyTrace,permits,slot,frame,count,ptr,BitVec.sub_eq_add_neg,BitVec.add_assoc,rd,w0,w1,w2]
  have run := loc.run e.code grant
  rw [tr] at run
  obtain ⟨fix,sp,pc,zero,mem⟩ := ready
  refine ⟨_,run,fix,sp,pc,zero,?_⟩
  rw [mem,result,reference,if_pos h]
  exact ⟨rfl,self _ _⟩

end Libp2p.McDropTail.X86_64
