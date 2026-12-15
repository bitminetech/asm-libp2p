import Proofs.SeenDropTailX86_64Segments
import Proofs.SeenDropTailReference
import Proofs.IdxDelX86_64Equal
namespace Libp2p.SeenDropTail.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



@[simp] theorem sizeAt0 : (instructions[0]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt1 : (instructions[1]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt2 : (instructions[2]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt3 : (instructions[3]?.getD default).len = 1 := rfl
@[simp] theorem sizeAt4 : (instructions[4]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt5 : (instructions[5]?.getD default).len = 3 := rfl

theorem testNE (f : Flags) (a : Val) (v : Bool) :
    Cc.eval .ne (Flags.logic .q a v f) = !(decide (a = 0)) := by
  change (!Cc.eval .e (Flags.logic .q a v f)) = _
  rw [IdxDel.X86_64.zeroFlag]

def Ready (b : Val) (s t : Cpu) (q : Request) :=
  t.rip = b+15 ∧ t.ms = none ∧ Kept s t ∧ t.regs.rsp = s.regs.rsp ∧
  t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧ t.regs.rdx = s.regs.rdx ∧
  t.mem = s.mem.writeSize .q s.regs.rcx (word (q.used-1))

theorem empty (e : Boundary r b s q) (h : q.used = 0) :
    ∃ t, Segment r b s (prologue b s q) t ∧ Preserved s t ∧ t.regs.rax = 0 ∧ t.mem = s.mem := by
  have cr := e.canonicalRet
  unfold ret at cr
  let xs : List (Fin 6) := [0,1,2,3]
  have check : Located b s xs ∧ trace s xs = prologue b s q ∧
      Preserved s (roll s xs) ∧ (roll s xs).regs.rax = 0 ∧ (roll s xs).mem = s.mem := by
    simp [Ready,Preserved,Kept,xs,roll,trace,Located,effect,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      ShellSize.X86_64.trunc_quad,testNE,prologue,e.counter,h,e.codeImage,e.entry,e.live,cr]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace s xs, permits r o := by
    rw [tr]
    simp [prologue,h,permits,e.read,e.readReturn,e.write]
  have step := loc.run e.code grant
  rw [tr] at step
  exact ⟨_,step,ready⟩

theorem decrement (e : Boundary r b s q) (h : q.used ≠ 0) :
    ∃ t, Segment r b s (prologue b s q) t ∧ Ready b s t q := by
  obtain ⟨nz,dec⟩ := countFacts e.valid h
  change word q.used ≠ 0#64 at nz
  change word q.used - 1#64 = _ at dec
  change word q.used ≠ 0#64 at nz
  change word q.used - 1#64 = _ at dec
  have cr := e.canonicalRet
  unfold ret at cr
  have jump : canonical (b+9#64) = true := e.branch 9 (by decide)
  let xs : List (Fin 6) := [0,1,2,4,5]
  have check : Located b s xs ∧ trace s xs = prologue b s q ∧
      Ready b s (roll s xs) q := by
    simp [Ready,Preserved,Kept,xs,roll,trace,Located,effect,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,BitVec.add_assoc,
      ShellSize.X86_64.trunc_quad,testNE,prologue,e.counter,h,e.codeImage,e.entry,e.live,cr,nz,dec,jump]
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace s xs, permits r o := by
    rw [tr]
    simp [prologue,h,permits,e.read,e.readReturn,e.write]
  have step := loc.run e.code grant
  rw [tr] at step
  exact ⟨_,step,ready⟩

end Libp2p.SeenDropTail.X86_64
