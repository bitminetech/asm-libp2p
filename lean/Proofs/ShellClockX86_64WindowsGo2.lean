import Proofs.ShellClockX86_64WindowsGo0
namespace Libp2p.ShellClock.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem} {q : Samples}

theorem go2 (e : Boundary r b s) (h : Back b s 1 v)
    (rc : v.regs.rax = q.second) (branch : ¬LowZero q.second)
    (v8 : v.mem.readSize .q (entry s+8) = q.sec) (v16 : v.mem.readSize .q (entry s+16) = q.nano) (range : CounterRange q.sec q.nano) :
    ∃ u, Single r b v (go2Trace b s) u ∧
      (Dispatch b s 2 u ∧ u.mem = (((v.mem.writeSize .q (entry s+40) (windowsUs q.sec q.nano)).writeSize .q (entry s) ((windowsUs q.sec q.nano)/1000))).writeSize .q (link s) (resume b 2)) := by
  obtain ⟨ip,alive,held,stk,safe,ptr⟩ := h
  have im := loaded e safe.st
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := held
  try simp [LowZero,ne_eq] at branch
  have target := e.apiTarget 2 (by decide)
  have lnk := e.linkW
  have spill := safe.spill e
  have sr := e.spillR
  have r8 := e.read 8 (by decide)
  have r16 := e.read 16 (by decide)
  have h40 := safe.write 40 (by decide) (windowsUs q.sec q.nano)
  have im40 := loaded e h40.st
  have wr40 := e.write 40 (by decide)
  have h0 := h40.write 0 (by decide) ((windowsUs q.sec q.nano)/1000)
  have im0 := loaded e h0.st
  have wr0 := e.write 0 (by decide)
  have hdWide : Value.divPairU .q (Value.mulPair .q q.sec 1000000#64).2 (q.sec*1000000#64) q.nano = some (windowsUs q.sec q.nano,word (q.sec.toNat*1000000 % q.nano.toNat)) := wide range
  have ne : q.nano ≠ 0 := by intro hz;have := range.positive;rw [hz] at this;exact Nat.lt_irrefl 0 this
  have n1000 (v : Word) : Value.divPairU .q 0#64 v 1000#64 = some (v/1000#64, word (v.toNat % 1000)) := narrowFixed v 1000 (by decide)
  have n10000000 (v : Word) : Value.divPairU .q 0#64 v 10000000#64 = some (v/10000000#64, word (v.toNat % 10000000)) := narrowFixed v 10000000 (by decide)
  have n1000000000 (v : Word) : Value.divPairU .q 0#64 v 1000000000#64 = some (v/1000000000#64, word (v.toNat % 1000000000)) := narrowFixed v 1000000000 (by decide)
  simp -implicitDefEqProofs [entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,ret,link] at ip stk rc target lnk spill sr r8 v8 r16 v16 im40 wr40 im0 wr0
  apply execute e (xs:=go2Path)
  try simp [LowZero,ne_eq] at branch
  simp only [dispatch_iff,arg2]
  simp -implicitDefEqProofs [go2Path,go2Trace,Located,trace,roll,effect,Kept,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,Cpu.setMdPair,divStep,mulStep,
      LowZero,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,Flags.subResult,qtrunc,low,masked,zero32,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,ret,link,(show Value.trunc .d 32#64 = 32#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),(show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 2#64 = 2#64 by decide),(show Value.trunc .d 6#64 = 6#64 by decide),(show Value.trunc .d 8#64 = 8#64 by decide),(show Value.trunc .d 228#64 = 228#64 by decide),(show Value.trunc .d 318#64 = 318#64 by decide),(show Value.trunc .d 1000#64 = 1000#64 by decide),(show Value.trunc .d 1000000#64 = 1000000#64 by decide),(show Value.trunc .d 10000000#64 = 10000000#64 by decide),(show Value.trunc .d 1000000000#64 = 1000000000#64 by decide),
    alive,im,k0,k1,k2,k3,k4,k5,k6,k7,k8,branch,readStored,ne,hdWide,n1000,n10000000,n1000000000,ip,stk,rc,target,lnk,spill,sr,r8,v8,r16,v16,im40,wr40,im0,wr0]

end Libp2p.ShellClock.X86_64.Windows
