import Proofs.ShellFlushX86_64MacOSMemory
namespace Libp2p.ShellFlush.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {τ : Word} {q : ShellConnEvent.Request} {l : ShellDrop.Lease}

def spill1 (s : Cpu) (m : Mem) := store m (frame s+word 144) (s.regs.rbx)
theorem spillOk1 : Stable (temporary τ s) m (spill1 s m) :=
  by unfold spill1 store; exact (reflStable (temporary τ s) m).word (v:=s.regs.rbx) (stackSlot (τ:=τ) s 144 (by decide))

def spill2 (s : Cpu) (m : Mem) := store (spill1 s m) (frame s+word 136) (s.regs.rbp)
theorem spillOk2 : Stable (temporary τ s) m (spill2 s m) :=
  by unfold spill2 store; exact (spillOk1 (s:=s) (m:=m)).word (v:=s.regs.rbp) (stackSlot (τ:=τ) s 136 (by decide))

def spill3 (s : Cpu) (m : Mem) := store (spill2 s m) (frame s+word 128) (s.regs.r12)
theorem spillOk3 : Stable (temporary τ s) m (spill3 s m) :=
  by unfold spill3 store; exact (spillOk2 (s:=s) (m:=m)).word (v:=s.regs.r12) (stackSlot (τ:=τ) s 128 (by decide))

def spill4 (s : Cpu) (m : Mem) := store (spill3 s m) (frame s+word 120) (s.regs.r13)
theorem spillOk4 : Stable (temporary τ s) m (spill4 s m) :=
  by unfold spill4 store; exact (spillOk3 (s:=s) (m:=m)).word (v:=s.regs.r13) (stackSlot (τ:=τ) s 120 (by decide))

def spill5 (s : Cpu) (m : Mem) := store (spill4 s m) (frame s+word 112) (s.regs.r14)
theorem spillOk5 : Stable (temporary τ s) m (spill5 s m) :=
  by unfold spill5 store; exact (spillOk4 (s:=s) (m:=m)).word (v:=s.regs.r14) (stackSlot (τ:=τ) s 112 (by decide))

def spill6 (s : Cpu) (m : Mem) := store (spill5 s m) (frame s+word 104) (s.regs.r15)
theorem spillOk6 : Stable (temporary τ s) m (spill6 s m) :=
  by unfold spill6 store; exact (spillOk5 (s:=s) (m:=m)).word (v:=s.regs.r15) (stackSlot (τ:=τ) s 104 (by decide))

def initial (s : Cpu) := spill6 s s.mem

theorem saveOK (s : Cpu) : saved s (initial s) := by
  have skip144_136 := skipWord (frame s) 144 136 (by decide) (by decide) (by decide)
  have skip144_128 := skipWord (frame s) 144 128 (by decide) (by decide) (by decide)
  have skip144_120 := skipWord (frame s) 144 120 (by decide) (by decide) (by decide)
  have skip144_112 := skipWord (frame s) 144 112 (by decide) (by decide) (by decide)
  have skip144_104 := skipWord (frame s) 144 104 (by decide) (by decide) (by decide)
  have skip136_128 := skipWord (frame s) 136 128 (by decide) (by decide) (by decide)
  have skip136_120 := skipWord (frame s) 136 120 (by decide) (by decide) (by decide)
  have skip136_112 := skipWord (frame s) 136 112 (by decide) (by decide) (by decide)
  have skip136_104 := skipWord (frame s) 136 104 (by decide) (by decide) (by decide)
  have skip128_120 := skipWord (frame s) 128 120 (by decide) (by decide) (by decide)
  have skip128_112 := skipWord (frame s) 128 112 (by decide) (by decide) (by decide)
  have skip128_104 := skipWord (frame s) 128 104 (by decide) (by decide) (by decide)
  have skip120_112 := skipWord (frame s) 120 112 (by decide) (by decide) (by decide)
  have skip120_104 := skipWord (frame s) 120 104 (by decide) (by decide) (by decide)
  have skip112_104 := skipWord (frame s) 112 104 (by decide) (by decide) (by decide)
  simp [word] at skip144_136 skip144_128 skip144_120 skip144_112 skip144_104 skip136_128 skip136_120 skip136_112 skip136_104 skip128_120 skip128_112 skip128_104 skip120_112 skip120_104 skip112_104
  simp [saved,initial,spill1,spill2,spill3,spill4,spill5,spill6,store,word,readStored,skip144_136,skip144_128,skip144_120,skip144_112,skip144_104,skip136_128,skip136_120,skip136_112,skip136_104,skip128_120,skip128_112,skip128_104,skip120_112,skip120_104,skip112_104]

theorem saveAll (e : Boundary r τ b s q l) :
    ∃ u, Single r b s (saveTrace b s) u ∧ StateAt b s 20 (initial s) u ∧
      u.regs.rbx = context s ∧ u.regs.rbp = events s ∧ u.regs.rsi = events s := by
  have w144 := (e.scratch 144 (by decide)).2
  have im1 := loaded e (localOnly (spillOk1 (τ := τ) (s := s) (m := s.mem)))
  have w136 := (e.scratch 136 (by decide)).2
  have im2 := loaded e (localOnly (spillOk2 (τ := τ) (s := s) (m := s.mem)))
  have w128 := (e.scratch 128 (by decide)).2
  have im3 := loaded e (localOnly (spillOk3 (τ := τ) (s := s) (m := s.mem)))
  have w120 := (e.scratch 120 (by decide)).2
  have im4 := loaded e (localOnly (spillOk4 (τ := τ) (s := s) (m := s.mem)))
  have w112 := (e.scratch 112 (by decide)).2
  have im5 := loaded e (localOnly (spillOk5 (τ := τ) (s := s) (m := s.mem)))
  have w104 := (e.scratch 104 (by decide)).2
  have im := loaded e (localOnly (spillOk6 (τ := τ) (s := s) (m := s.mem)))
  simp [word,frame,link,desc,BitVec.add_assoc,BitVec.sub_eq_add_neg,context,events,store,spill1,spill2,spill3,spill4,spill5,spill6] at w144 im1 w136 im2 w128 im3 w120 im4 w112 im5 w104 im
  apply execute (xs:=savePath) e
  simp only [StateAt]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,Held,savePath,saveTrace,spill1,
    spill2,spill3,spill4,spill5,spill6,initial,
    context,events,frame,BitVec.sub_eq_add_neg,e.start,e.running,
    e.codeImage,w144,im1,w136,im2,w128,
    im3,w120,im4,w112,im5,w104,
    im]

end Libp2p.ShellFlush.X86_64.MacOS
