import Proofs.ShellUdpReadX86_64MacOSMemory
namespace Libp2p.ShellUdpRead.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {τ : Word} {q : Request}

def spill1 (s : Cpu) (m : Mem) := store m (frame s+word 288) (s.regs.rbx)
theorem spillOk1 : Stable (temporary τ s) m (spill1 s m) :=
  by unfold spill1 store; exact (reflStable (temporary τ s) m).word (v:=s.regs.rbx) (stackSlot (τ:=τ) s 288 (by decide))

def spill2 (s : Cpu) (m : Mem) := store (spill1 s m) (frame s+word 280) (s.regs.rbp)
theorem spillOk2 : Stable (temporary τ s) m (spill2 s m) :=
  by unfold spill2 store; exact (spillOk1 (s:=s) (m:=m)).word (v:=s.regs.rbp) (stackSlot (τ:=τ) s 280 (by decide))

def spill3 (s : Cpu) (m : Mem) := store (spill2 s m) (frame s+word 272) (s.regs.r12)
theorem spillOk3 : Stable (temporary τ s) m (spill3 s m) :=
  by unfold spill3 store; exact (spillOk2 (s:=s) (m:=m)).word (v:=s.regs.r12) (stackSlot (τ:=τ) s 272 (by decide))

def spill4 (s : Cpu) (m : Mem) := store (spill3 s m) (frame s+word 264) (s.regs.r13)
theorem spillOk4 : Stable (temporary τ s) m (spill4 s m) :=
  by unfold spill4 store; exact (spillOk3 (s:=s) (m:=m)).word (v:=s.regs.r13) (stackSlot (τ:=τ) s 264 (by decide))

def spill5 (s : Cpu) (m : Mem) := store (spill4 s m) (frame s+word 256) (s.regs.r14)
theorem spillOk5 : Stable (temporary τ s) m (spill5 s m) :=
  by unfold spill5 store; exact (spillOk4 (s:=s) (m:=m)).word (v:=s.regs.r14) (stackSlot (τ:=τ) s 256 (by decide))

def spill6 (s : Cpu) (m : Mem) := store (spill5 s m) (frame s+word 248) (s.regs.r15)
theorem spillOk6 : Stable (temporary τ s) m (spill6 s m) :=
  by unfold spill6 store; exact (spillOk5 (s:=s) (m:=m)).word (v:=s.regs.r15) (stackSlot (τ:=τ) s 248 (by decide))

def initial (s : Cpu) := spill6 s s.mem

theorem saveOK (s : Cpu) : saved s (initial s) := by
  have skip288_280 := skipWord (frame s) 288 280 (by decide) (by decide) (by decide)
  have skip288_272 := skipWord (frame s) 288 272 (by decide) (by decide) (by decide)
  have skip288_264 := skipWord (frame s) 288 264 (by decide) (by decide) (by decide)
  have skip288_256 := skipWord (frame s) 288 256 (by decide) (by decide) (by decide)
  have skip288_248 := skipWord (frame s) 288 248 (by decide) (by decide) (by decide)
  have skip280_272 := skipWord (frame s) 280 272 (by decide) (by decide) (by decide)
  have skip280_264 := skipWord (frame s) 280 264 (by decide) (by decide) (by decide)
  have skip280_256 := skipWord (frame s) 280 256 (by decide) (by decide) (by decide)
  have skip280_248 := skipWord (frame s) 280 248 (by decide) (by decide) (by decide)
  have skip272_264 := skipWord (frame s) 272 264 (by decide) (by decide) (by decide)
  have skip272_256 := skipWord (frame s) 272 256 (by decide) (by decide) (by decide)
  have skip272_248 := skipWord (frame s) 272 248 (by decide) (by decide) (by decide)
  have skip264_256 := skipWord (frame s) 264 256 (by decide) (by decide) (by decide)
  have skip264_248 := skipWord (frame s) 264 248 (by decide) (by decide) (by decide)
  have skip256_248 := skipWord (frame s) 256 248 (by decide) (by decide) (by decide)
  simp [word] at skip288_280 skip288_272 skip288_264 skip288_256 skip288_248 skip280_272 skip280_264 skip280_256 skip280_248 skip272_264 skip272_256 skip272_248 skip264_256 skip264_248 skip256_248
  simp [saved,initial,spill1,spill2,spill3,spill4,spill5,spill6,store,word,readStored,skip288_280,skip288_272,skip288_264,skip288_256,skip288_248,skip280_272,skip280_264,skip280_256,skip280_248,skip272_264,skip272_256,skip272_248,skip264_256,skip264_248,skip256_248]

theorem saveAll (e : Boundary r τ b s q) :
    ∃ u, Single r b s (saveTrace b s) u ∧ StateAt b s 23 (initial s) u ∧
      u.regs.rbx = context s ∧ u.regs.rbp = events s ∧ u.regs.rdx = indexPtr s := by
  have w288 := (e.scratch 288 (by decide)).2
  have im1 := loaded e (localOnly (spillOk1 (τ := τ) (s := s) (m := s.mem)))
  have w280 := (e.scratch 280 (by decide)).2
  have im2 := loaded e (localOnly (spillOk2 (τ := τ) (s := s) (m := s.mem)))
  have w272 := (e.scratch 272 (by decide)).2
  have im3 := loaded e (localOnly (spillOk3 (τ := τ) (s := s) (m := s.mem)))
  have w264 := (e.scratch 264 (by decide)).2
  have im4 := loaded e (localOnly (spillOk4 (τ := τ) (s := s) (m := s.mem)))
  have w256 := (e.scratch 256 (by decide)).2
  have im5 := loaded e (localOnly (spillOk5 (τ := τ) (s := s) (m := s.mem)))
  have w248 := (e.scratch 248 (by decide)).2
  have im := loaded e (localOnly (spillOk6 (τ := τ) (s := s) (m := s.mem)))
  simp [word,frame,link,desc,BitVec.add_assoc,BitVec.sub_eq_add_neg,context,events,store,spill1,spill2,spill3,spill4,spill5,spill6] at w288 im1 w280 im2 w272 im3 w264 im4 w256 im5 w248 im
  apply execute (xs:=savePath) e
  simp only [StateAt]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,savePath,
    saveTrace,spill1,spill2,spill3,spill4,spill5,
    spill6,initial,indexPtr,context,events,frame,
    BitVec.sub_eq_add_neg,e.start,e.running,e.codeImage,w288,im1,
    w280,im2,w272,im3,w264,im4,
    w256,im5,w248,im]

end Libp2p.ShellUdpRead.X86_64.MacOS
