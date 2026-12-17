import Proofs.ShellClockARM64WindowsGo0
namespace Libp2p.ShellClock.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory} {q : Samples}

private theorem imm16 : ((16960#64 &&& 18446744069414649855#64) ||| 983040#64) = 1000000#64 := by decide +kernel

private theorem const16 (s : State) (b : Word) :
    scalar b (scalar b s 15) 16 =
    ((scalar b s 15).writeReg64 (.gpr 13) 1000000#64).setPC (b+68) := by
  simp [scalar,r64,State.readReg64,State.setPC,RegFile.read,RegFile.write,State.writeReg64,address]

theorem go2 (e : Boundary b s) (h : Back b s 1 v)
    (rc : v.readReg64 .x0 = q.second) (branch : ¬LowZero q.second)
    (v8 : v.mem.read64 (entry s+8) = q.sec) (v16 : v.mem.read64 (entry s+16) = q.nano) (range : CounterRange q.sec q.nano) :
    ∃ u, Single b v (go2Trace b s) u ∧
      (Dispatch b s 2 u ∧ u.mem = ((v.mem.write64 (entry s+40) (windowsUs q.sec q.nano)).write64 (entry s) ((windowsUs q.sec q.nano)/1000))) := by
  obtain ⟨ip,alive,held,stk,safe,ptr⟩ := h
  have im := loaded e safe.st
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128] at reg vec
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (geometry e)
  try simp [LowZero,ne_eq] at branch
  have spill := safe.spill e
  have sr := safe.st.2.1 _ _ (e.stack 16 (by decide)).1
  have r8 := safe.st.2.1 _ _ (e.read 8 (by decide))
  have r16 := safe.st.2.1 _ _ (e.read 16 (by decide))
  have conv : q.sec / q.nano * 1000000#64 +
      (q.sec + -(q.sec / q.nano * q.nano)) * 1000000#64 / q.nano =
      windowsUs q.sec q.nano := by simpa [BitVec.sub_eq_add_neg] using counterSplit range
  have h40 := safe.write 40 (by decide) (windowsUs q.sec q.nano)
  have im40 := loaded e h40.st
  have w40 := (safe.st.2.2.1 (entry s+word 40) 8).trans (e.write 40 (by decide))
  have h0 := h40.write 0 (by decide) ((windowsUs q.sec q.nano)/1000)
  have im0 := loaded e h0.st
  have w0 := (h40.st.2.2.1 (entry s+word 0) 8).trans (e.write 0 (by decide))
  have ne : q.nano ≠ 0#64 := by intro hz;have := range.positive;rw [hz] at this;exact Nat.lt_irrefl 0 this
  simp -implicitDefEqProofs [entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,saved] at ip stk al rc spill sr r8 v8 r16 v16 im40 w40 im0 w0
  apply execute (xs:=go2Path)
  try simp [LowZero,ne_eq] at branch
  simp only [dispatch_iff,arg2]
  simp only [go2Path,Located,trace,roll,fin9,fin10,fin11,fin12,fin13,fin14,fin15,fin16,fin17,fin18,fin19,fin20,fin21,fin22,fin23,fin24,fin25,fin26]
  simp only [↓const16]
  simp -implicitDefEqProofs [↓imm16,go2Path,go2Trace,LowZero,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,saved,
    alive,im,tp,branch,ne,conv,ip,stk,al,rc,spill,sr,r8,v8,r16,v16,im40,w40,im0,w0]
  refine ⟨?_,vec⟩
  intro j lo hi
  have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
  have g6 : j ≠ 6#5 := by intro hz;subst j;revert lo hi;decide
  have g9 : j ≠ 9#5 := by intro hz;subst j;revert lo hi;decide
  have g10 : j ≠ 10#5 := by intro hz;subst j;revert lo hi;decide
  have g11 : j ≠ 11#5 := by intro hz;subst j;revert lo hi;decide
  have g12 : j ≠ 12#5 := by intro hz;subst j;revert lo hi;decide
  have g13 : j ≠ 13#5 := by intro hz;subst j;revert lo hi;decide
  have g30 : j ≠ 30#5 := by intro hz;subst j;revert lo hi;decide
  simp [RegFile.write,g0,g6,g9,g10,g11,g12,g13,g30,reg j lo hi]

end Libp2p.ShellClock.ARM64.Windows
