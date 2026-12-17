import Proofs.ShellClockX86_64Arithmetic
import Proofs.ShellClockX86_64WindowsNative
namespace Libp2p.ShellClock.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem} {q : Samples}

theorem fullMask (v : Word) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

theorem narrowFixed (v : Word) (d : Nat) (hd : 0 < (word d).toNat) :
    Value.divPairU .q 0#64 v (word d) = some (v/(word d), word (v.toNat % (word d).toNat)) :=
  narrow v _ hd

theorem dispatch_iff {j : Nat} : Dispatch b s j u ↔
    u.rip = origin b j ∧ u.ms = none ∧ Kept s u ∧
    u.regs.rsp = link s ∧ args s u j ∧ (ret u = resume b j) := by
  exact ⟨fun d => ⟨d.ip,d.run,d.held,d.stk,d.inputs,d.back⟩,
    fun d => ⟨d.1,d.2.1,d.2.2.1,d.2.2.2.1,d.2.2.2.2.1,d.2.2.2.2.2⟩⟩

theorem arg0 (s u : Cpu) : args s u 0 ↔ u.regs.rcx = (entry s+8) := Iff.rfl
theorem arg1 (s u : Cpu) : args s u 1 ↔ u.regs.rcx = (entry s+16) := Iff.rfl
theorem arg2 (s u : Cpu) : args s u 2 ↔ u.regs.rcx = (entry s+8) := Iff.rfl
theorem arg3 (s u : Cpu) : args s u 3 ↔ u.regs.rcx = 0 ∧ u.regs.rdx = (entry s+8) ∧ u.regs.r8 = 32 ∧ u.regs.r9 = 2 := Iff.rfl

theorem go0 (e : Boundary r b s) :
    ∃ u, Single r b s (go0Trace b s) u ∧
      (Dispatch b s 0 u ∧ u.mem = (initial s).writeSize .q (link s) (resume b 0)) := by
  have target := e.apiTarget 0 (by decide)
  have lnk := e.linkW
  have im := loaded e (beginSafe s).st
  have slotW := e.spillW
  simp -implicitDefEqProofs [entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,ret,link] at target lnk im slotW
  apply execute e (xs:=go0Path)
  simp only [dispatch_iff,arg0]
  simp -implicitDefEqProofs [go0Path,go0Trace,Located,trace,roll,effect,Kept,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,Cpu.setMdPair,divStep,mulStep,
      LowZero,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,Flags.subResult,qtrunc,low,masked,zero32,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,ret,link,(show Value.trunc .d 32#64 = 32#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),(show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 2#64 = 2#64 by decide),(show Value.trunc .d 6#64 = 6#64 by decide),(show Value.trunc .d 8#64 = 8#64 by decide),(show Value.trunc .d 228#64 = 228#64 by decide),(show Value.trunc .d 318#64 = 318#64 by decide),(show Value.trunc .d 1000#64 = 1000#64 by decide),(show Value.trunc .d 1000000#64 = 1000000#64 by decide),(show Value.trunc .d 10000000#64 = 10000000#64 by decide),(show Value.trunc .d 1000000000#64 = 1000000000#64 by decide),
    e.start,e.running,e.codeImage,readStored,target,lnk,im,slotW]

end Libp2p.ShellClock.X86_64.Windows
