import Proofs.ShellUdpReadARM64MacOSMemory
namespace Libp2p.ShellUdpRead.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {τ : Word} {q : Request}

def spill1 (s : State) (m : Memory) := store m (frame s+word 0) (s.readReg64 .x29)
theorem spillOk1 : Stable (temporary τ s) m (spill1 s m) :=
  by unfold spill1 store; exact (reflStable (temporary τ s) m).word (v:=s.readReg64 .x29) (stackSlot (τ:=τ) s 0 (by decide))

def spill2 (s : State) (m : Memory) := store (spill1 s m) (frame s+word 8) (s.readReg64 .lr)
theorem spillOk2 : Stable (temporary τ s) m (spill2 s m) :=
  by unfold spill2 store; exact (spillOk1 (s:=s) (m:=m)).word (v:=s.readReg64 .lr) (stackSlot (τ:=τ) s 8 (by decide))

def spill3 (s : State) (m : Memory) := store (spill2 s m) (frame s+word 16) (s.readReg64 (.gpr 19))
theorem spillOk3 : Stable (temporary τ s) m (spill3 s m) :=
  by unfold spill3 store; exact (spillOk2 (s:=s) (m:=m)).word (v:=s.readReg64 (.gpr 19)) (stackSlot (τ:=τ) s 16 (by decide))

def spill4 (s : State) (m : Memory) := store (spill3 s m) (frame s+word 24) (s.readReg64 (.gpr 20))
theorem spillOk4 : Stable (temporary τ s) m (spill4 s m) :=
  by unfold spill4 store; exact (spillOk3 (s:=s) (m:=m)).word (v:=s.readReg64 (.gpr 20)) (stackSlot (τ:=τ) s 24 (by decide))

def spill5 (s : State) (m : Memory) := store (spill4 s m) (frame s+word 32) (s.readReg64 (.gpr 21))
theorem spillOk5 : Stable (temporary τ s) m (spill5 s m) :=
  by unfold spill5 store; exact (spillOk4 (s:=s) (m:=m)).word (v:=s.readReg64 (.gpr 21)) (stackSlot (τ:=τ) s 32 (by decide))

def spill6 (s : State) (m : Memory) := store (spill5 s m) (frame s+word 40) (s.readReg64 (.gpr 22))
theorem spillOk6 : Stable (temporary τ s) m (spill6 s m) :=
  by unfold spill6 store; exact (spillOk5 (s:=s) (m:=m)).word (v:=s.readReg64 (.gpr 22)) (stackSlot (τ:=τ) s 40 (by decide))

def spill7 (s : State) (m : Memory) := store (spill6 s m) (frame s+word 48) (s.readReg64 (.gpr 23))
theorem spillOk7 : Stable (temporary τ s) m (spill7 s m) :=
  by unfold spill7 store; exact (spillOk6 (s:=s) (m:=m)).word (v:=s.readReg64 (.gpr 23)) (stackSlot (τ:=τ) s 48 (by decide))

def spill8 (s : State) (m : Memory) := store (spill7 s m) (frame s+word 56) (s.readReg64 (.gpr 24))
theorem spillOk8 : Stable (temporary τ s) m (spill8 s m) :=
  by unfold spill8 store; exact (spillOk7 (s:=s) (m:=m)).word (v:=s.readReg64 (.gpr 24)) (stackSlot (τ:=τ) s 56 (by decide))

def initial (s : State) := spill8 s s.mem

theorem saveOK (s : State) : saved s (initial s) := by
  have skip0_8 := skipWord (frame s) 0 8 (by decide) (by decide) (by decide)
  have skip0_16 := skipWord (frame s) 0 16 (by decide) (by decide) (by decide)
  have skip0_24 := skipWord (frame s) 0 24 (by decide) (by decide) (by decide)
  have skip0_32 := skipWord (frame s) 0 32 (by decide) (by decide) (by decide)
  have skip0_40 := skipWord (frame s) 0 40 (by decide) (by decide) (by decide)
  have skip0_48 := skipWord (frame s) 0 48 (by decide) (by decide) (by decide)
  have skip0_56 := skipWord (frame s) 0 56 (by decide) (by decide) (by decide)
  have skip8_16 := skipWord (frame s) 8 16 (by decide) (by decide) (by decide)
  have skip8_24 := skipWord (frame s) 8 24 (by decide) (by decide) (by decide)
  have skip8_32 := skipWord (frame s) 8 32 (by decide) (by decide) (by decide)
  have skip8_40 := skipWord (frame s) 8 40 (by decide) (by decide) (by decide)
  have skip8_48 := skipWord (frame s) 8 48 (by decide) (by decide) (by decide)
  have skip8_56 := skipWord (frame s) 8 56 (by decide) (by decide) (by decide)
  have skip16_24 := skipWord (frame s) 16 24 (by decide) (by decide) (by decide)
  have skip16_32 := skipWord (frame s) 16 32 (by decide) (by decide) (by decide)
  have skip16_40 := skipWord (frame s) 16 40 (by decide) (by decide) (by decide)
  have skip16_48 := skipWord (frame s) 16 48 (by decide) (by decide) (by decide)
  have skip16_56 := skipWord (frame s) 16 56 (by decide) (by decide) (by decide)
  have skip24_32 := skipWord (frame s) 24 32 (by decide) (by decide) (by decide)
  have skip24_40 := skipWord (frame s) 24 40 (by decide) (by decide) (by decide)
  have skip24_48 := skipWord (frame s) 24 48 (by decide) (by decide) (by decide)
  have skip24_56 := skipWord (frame s) 24 56 (by decide) (by decide) (by decide)
  have skip32_40 := skipWord (frame s) 32 40 (by decide) (by decide) (by decide)
  have skip32_48 := skipWord (frame s) 32 48 (by decide) (by decide) (by decide)
  have skip32_56 := skipWord (frame s) 32 56 (by decide) (by decide) (by decide)
  have skip40_48 := skipWord (frame s) 40 48 (by decide) (by decide) (by decide)
  have skip40_56 := skipWord (frame s) 40 56 (by decide) (by decide) (by decide)
  have skip48_56 := skipWord (frame s) 48 56 (by decide) (by decide) (by decide)
  simp [word] at skip0_8 skip0_16 skip0_24 skip0_32 skip0_40 skip0_48 skip0_56 skip8_16 skip8_24 skip8_32 skip8_40 skip8_48 skip8_56 skip16_24 skip16_32 skip16_40 skip16_48 skip16_56 skip24_32 skip24_40 skip24_48 skip24_56 skip32_40 skip32_48 skip32_56 skip40_48 skip40_56 skip48_56
  simp [saved,initial,spill1,spill2,spill3,spill4,spill5,spill6,spill7,spill8,store,word,readWordWrite,skip0_8,skip0_16,skip0_24,skip0_32,skip0_40,skip0_48,skip0_56,skip8_16,skip8_24,skip8_32,skip8_40,skip8_48,skip8_56,skip16_24,skip16_32,skip16_40,skip16_48,skip16_56,skip24_32,skip24_40,skip24_48,skip24_56,skip32_40,skip32_48,skip32_56,skip40_48,skip40_56,skip48_56]

theorem saveAll (e : Boundary τ b s q) :
    ∃ u, Single b s (saveTrace b s) u ∧ StateAt b s 28 (initial s) u ∧
      u.readReg64 (.gpr 19) = context s ∧ u.readReg64 (.gpr 20) = events s ∧ u.readReg64 (.gpr 2) = indexPtr s := by
  have al := PeerEvict.ARM64.spAlignedOf s e.stackAlignment
  have fa := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  have w0 := (e.scratch 0 (by decide)).2
  have w8 := (e.scratch 8 (by decide)).2
  have im2 := loaded e (localOnly (spillOk2 (τ := τ) (s := s) (m := s.mem)))
  have w16 := (e.scratch 16 (by decide)).2
  rw [← (spillOk2 (τ := τ) (s := s) (m := s.mem)).2.2.1] at w16
  have w24 := (e.scratch 24 (by decide)).2
  rw [← (spillOk2 (τ := τ) (s := s) (m := s.mem)).2.2.1] at w24
  have im4 := loaded e (localOnly (spillOk4 (τ := τ) (s := s) (m := s.mem)))
  have w32 := (e.scratch 32 (by decide)).2
  rw [← (spillOk4 (τ := τ) (s := s) (m := s.mem)).2.2.1] at w32
  have w40 := (e.scratch 40 (by decide)).2
  rw [← (spillOk4 (τ := τ) (s := s) (m := s.mem)).2.2.1] at w40
  have im6 := loaded e (localOnly (spillOk6 (τ := τ) (s := s) (m := s.mem)))
  have w48 := (e.scratch 48 (by decide)).2
  rw [← (spillOk6 (τ := τ) (s := s) (m := s.mem)).2.2.1] at w48
  have w56 := (e.scratch 56 (by decide)).2
  rw [← (spillOk6 (τ := τ) (s := s) (m := s.mem)).2.2.1] at w56
  have im := loaded e (localOnly (spillOk8 (τ := τ) (s := s) (m := s.mem)))
  simp [word,frame,link,desc,BitVec.add_assoc,BitVec.sub_eq_add_neg,context,events,store,State.spAligned,Reg.lr,Reg.x0,Reg.x1,Reg.x29,State.readReg64,RegFile.read,spill1,spill2,spill3,spill4,spill5,spill6,spill7,spill8] at al fa w0 w8 im2 w16 w24 im4 w32 w40 im6 w48 w56 im
  apply execute (xs:=savePath)
  simp only [StateAt]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    savePath,saveTrace,spill1,spill2,spill3,spill4,
    spill5,spill6,spill7,spill8,initial,indexPtr,
    context,events,frame,BitVec.sub_eq_add_neg,e.start,e.running,
    e.code,al,fa,w0,w8,im2,
    w16,w24,im4,w32,w40,im6,
    w48,w56,im]
  all_goals
    intro j hj
    have g19 : j ≠ 19#5 := by intro hz;subst j;revert hj;decide
    have g20 : j ≠ 20#5 := by intro hz;subst j;revert hj;decide
    have g29 : j ≠ 29#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g19,g20,g29]

end Libp2p.ShellUdpRead.ARM64.MacOS
