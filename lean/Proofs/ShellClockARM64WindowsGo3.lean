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

private theorem imm30 : ((32768#64 &&& 18446744069414649855#64) ||| 3577610240#64) = 3577643008#64 := by decide +kernel
private theorem imm31 : ((3577643008#64 &&& 18446462603027808255#64) ||| 195567040856064#64) = 195570618499072#64 := by decide +kernel
private theorem imm32 : ((195570618499072#64 &&& 281474976710655#64) ||| 116249165381500928#64) = 116444736000000000#64 := by decide +kernel
private theorem imm35 : ((38528#64 &&& 18446744069414649855#64) ||| 9961472#64) = 10000000#64 := by decide +kernel

private theorem const30 (s : State) (b : Word) :
    scalar b (scalar b s 29) 30 =
    ((scalar b s 29).writeReg64 (.gpr 10) 3577643008#64).setPC (b+124) := by
  simp [scalar,r64,State.readReg64,State.setPC,RegFile.read,RegFile.write,State.writeReg64,address]

private theorem const31 (s : State) (b : Word) :
    scalar b (scalar b (scalar b s 29) 30) 31 =
    ((scalar b (scalar b s 29) 30).writeReg64 (.gpr 10) 195570618499072#64).setPC (b+128) := by
  simp [scalar,r64,State.readReg64,State.setPC,RegFile.read,RegFile.write,State.writeReg64,address]

private theorem const32 (s : State) (b : Word) :
    scalar b (scalar b (scalar b (scalar b s 29) 30) 31) 32 =
    ((scalar b (scalar b (scalar b s 29) 30) 31).writeReg64 (.gpr 10) 116444736000000000#64).setPC (b+132) := by
  simp [scalar,r64,State.readReg64,State.setPC,RegFile.read,RegFile.write,State.writeReg64,address]

private theorem const35 (s : State) (b : Word) :
    scalar b (scalar b s 34) 35 =
    ((scalar b s 34).writeReg64 (.gpr 10) 10000000#64).setPC (b+144) := by
  simp [scalar,r64,State.readReg64,State.setPC,RegFile.read,RegFile.write,State.writeReg64,address]

theorem go3 (e : Boundary b s) (h : Back b s 2 v)
    (v8 : v.mem.read64 (entry s+8) = q.realtime)  :
    ∃ u, Single b v (go3Trace b s) u ∧
      (Dispatch b s 3 u ∧ u.mem = (v.mem.write64 (entry s+48) (windowsUnix q.realtime))) := by
  obtain ⟨ip,alive,held,stk,safe,ptr⟩ := h
  have im := loaded e safe.st
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128] at reg vec
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (geometry e)
  have spill := safe.spill e
  have sr := safe.st.2.1 _ _ (e.stack 16 (by decide)).1
  have r8 := safe.st.2.1 _ _ (e.read 8 (by decide))
  have h48 := safe.write 48 (by decide) (windowsUnix q.realtime)
  have im48 := loaded e h48.st
  have w48 := (safe.st.2.2.1 (entry s+word 48) 8).trans (e.write 48 (by decide))
  simp -implicitDefEqProofs [entry,frame,origin,resume,word,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,saved] at ip stk al spill sr r8 v8 im48 w48
  apply execute (xs:=go3Path)
  simp only [dispatch_iff,arg3]
  simp only [go3Path,Located,trace,roll,fin27,fin28,fin29,fin30,fin31,fin32,fin33,fin34,fin35,fin36,fin37,fin38,fin39,fin40,fin41,fin42]
  simp only [↓const30,↓const31,↓const32,↓const35]
  simp -implicitDefEqProofs [↓imm30,↓imm31,↓imm32,↓imm35,go3Path,go3Trace,LowZero,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,entry,frame,origin,resume,word,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,saved,
    alive,im,tp,ip,stk,al,spill,sr,r8,v8,im48,w48]
  refine ⟨?_,vec⟩
  intro j lo hi
  have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
  have g1 : j ≠ 1#5 := by intro hz;subst j;revert lo hi;decide
  have g2 : j ≠ 2#5 := by intro hz;subst j;revert lo hi;decide
  have g3 : j ≠ 3#5 := by intro hz;subst j;revert lo hi;decide
  have g6 : j ≠ 6#5 := by intro hz;subst j;revert lo hi;decide
  have g9 : j ≠ 9#5 := by intro hz;subst j;revert lo hi;decide
  have g10 : j ≠ 10#5 := by intro hz;subst j;revert lo hi;decide
  have g30 : j ≠ 30#5 := by intro hz;subst j;revert lo hi;decide
  simp [RegFile.write,g0,g1,g2,g3,g6,g9,g10,g30,reg j lo hi]

end Libp2p.ShellClock.ARM64.Windows
