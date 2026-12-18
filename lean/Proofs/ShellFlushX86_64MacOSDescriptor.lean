import Proofs.ShellFlushX86_64MacOSChild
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


variable {x d err : Word}

theorem moveFields (eq : u.mem = moveArgs s m x d b) :
    u.mem.readSize .q (desc s+0) = 1 ∧
    u.mem.readSize .q (desc s+8) = 0 ∧
    u.mem.readSize .q (desc s+16) = d ∧
    u.mem.readSize .q (desc s+24) = x ∧
    u.mem.readSize .q (desc s+32) = 0 ∧
    u.mem.readSize .q (desc s+40) = d-x := by
  have sep48_56 := skipWord (frame s) 48 56 (by decide) (by decide) (by decide)
  have sep48_64 := skipWord (frame s) 48 64 (by decide) (by decide) (by decide)
  have sep48_72 := skipWord (frame s) 48 72 (by decide) (by decide) (by decide)
  have sep48_80 := skipWord (frame s) 48 80 (by decide) (by decide) (by decide)
  have sep48_88 := skipWord (frame s) 48 88 (by decide) (by decide) (by decide)
  have back48 (m : Mem) (pc : Word) :
      (m.writeSize .q (link s) pc).readSize .q (frame s+word 48) =
        m.readSize .q (frame s+word 48) := by
    rw [show frame s+word 48 = link s+word 56 by simp [link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]]
    simpa [word] using skipWord (link s) 56 0 (by decide) (by decide) (by decide) m pc
  have sep56_64 := skipWord (frame s) 56 64 (by decide) (by decide) (by decide)
  have sep56_72 := skipWord (frame s) 56 72 (by decide) (by decide) (by decide)
  have sep56_80 := skipWord (frame s) 56 80 (by decide) (by decide) (by decide)
  have sep56_88 := skipWord (frame s) 56 88 (by decide) (by decide) (by decide)
  have back56 (m : Mem) (pc : Word) :
      (m.writeSize .q (link s) pc).readSize .q (frame s+word 56) =
        m.readSize .q (frame s+word 56) := by
    rw [show frame s+word 56 = link s+word 64 by simp [link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]]
    simpa [word] using skipWord (link s) 64 0 (by decide) (by decide) (by decide) m pc
  have sep64_72 := skipWord (frame s) 64 72 (by decide) (by decide) (by decide)
  have sep64_80 := skipWord (frame s) 64 80 (by decide) (by decide) (by decide)
  have sep64_88 := skipWord (frame s) 64 88 (by decide) (by decide) (by decide)
  have back64 (m : Mem) (pc : Word) :
      (m.writeSize .q (link s) pc).readSize .q (frame s+word 64) =
        m.readSize .q (frame s+word 64) := by
    rw [show frame s+word 64 = link s+word 72 by simp [link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]]
    simpa [word] using skipWord (link s) 72 0 (by decide) (by decide) (by decide) m pc
  have sep72_80 := skipWord (frame s) 72 80 (by decide) (by decide) (by decide)
  have sep72_88 := skipWord (frame s) 72 88 (by decide) (by decide) (by decide)
  have back72 (m : Mem) (pc : Word) :
      (m.writeSize .q (link s) pc).readSize .q (frame s+word 72) =
        m.readSize .q (frame s+word 72) := by
    rw [show frame s+word 72 = link s+word 80 by simp [link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]]
    simpa [word] using skipWord (link s) 80 0 (by decide) (by decide) (by decide) m pc
  have sep80_88 := skipWord (frame s) 80 88 (by decide) (by decide) (by decide)
  have back80 (m : Mem) (pc : Word) :
      (m.writeSize .q (link s) pc).readSize .q (frame s+word 80) =
        m.readSize .q (frame s+word 80) := by
    rw [show frame s+word 80 = link s+word 88 by simp [link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]]
    simpa [word] using skipWord (link s) 88 0 (by decide) (by decide) (by decide) m pc
  have back88 (m : Mem) (pc : Word) :
      (m.writeSize .q (link s) pc).readSize .q (frame s+word 88) =
        m.readSize .q (frame s+word 88) := by
    rw [show frame s+word 88 = link s+word 96 by simp [link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]]
    simpa [word] using skipWord (link s) 96 0 (by decide) (by decide) (by decide) m pc
  simp [word] at sep48_56 sep48_64 sep48_72 sep48_80 sep48_88 back48 sep56_64 sep56_72 sep56_80 sep56_88 back56 sep64_72 sep64_80 sep64_88 back64 sep72_80 sep72_88 back72 sep80_88 back80 back88
  rw [eq]
  simp [word,desc,store,BitVec.add_assoc,moveArgs,move1,move2,move3,move4,move5,move6,sep48_56,sep48_64,sep48_72,sep48_80,sep48_88,back48,sep56_64,sep56_72,sep56_80,sep56_88,back56,sep64_72,sep64_80,sep64_88,back64,sep72_80,sep72_88,back72,sep80_88,back80,back88,readStored]

theorem notifyFields (eq : u.mem = notifyArgs s m q x b) :
    u.mem.readSize .q (desc s+0) = 5 ∧
    u.mem.readSize .q (desc s+8) = q.handle ∧
    u.mem.readSize .q (desc s+16) = x := by
  have sep48_56 := skipWord (frame s) 48 56 (by decide) (by decide) (by decide)
  have sep48_64 := skipWord (frame s) 48 64 (by decide) (by decide) (by decide)
  have back48 (m : Mem) (pc : Word) :
      (m.writeSize .q (link s) pc).readSize .q (frame s+word 48) =
        m.readSize .q (frame s+word 48) := by
    rw [show frame s+word 48 = link s+word 56 by simp [link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]]
    simpa [word] using skipWord (link s) 56 0 (by decide) (by decide) (by decide) m pc
  have sep56_64 := skipWord (frame s) 56 64 (by decide) (by decide) (by decide)
  have back56 (m : Mem) (pc : Word) :
      (m.writeSize .q (link s) pc).readSize .q (frame s+word 56) =
        m.readSize .q (frame s+word 56) := by
    rw [show frame s+word 56 = link s+word 64 by simp [link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]]
    simpa [word] using skipWord (link s) 64 0 (by decide) (by decide) (by decide) m pc
  have back64 (m : Mem) (pc : Word) :
      (m.writeSize .q (link s) pc).readSize .q (frame s+word 64) =
        m.readSize .q (frame s+word 64) := by
    rw [show frame s+word 64 = link s+word 72 by simp [link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]]
    simpa [word] using skipWord (link s) 72 0 (by decide) (by decide) (by decide) m pc
  simp [word] at sep48_56 sep48_64 back48 sep56_64 back56 back64
  rw [eq]
  simp [word,desc,store,BitVec.add_assoc,notifyArgs,notify1,notify2,notify3,sep48_56,sep48_64,back48,sep56_64,back56,back64,readStored]

theorem dropFields (eq : u.mem = dropArgs s m err b) :
    u.mem.readSize .q (desc s+0) = err := by
  have back48 (m : Mem) (pc : Word) :
      (m.writeSize .q (link s) pc).readSize .q (frame s+word 48) =
        m.readSize .q (frame s+word 48) := by
    rw [show frame s+word 48 = link s+word 56 by simp [link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]]
    simpa [word] using skipWord (link s) 56 0 (by decide) (by decide) (by decide) m pc
  simp [word] at back48
  rw [eq]
  simp [word,desc,store,BitVec.add_assoc,dropArgs,drop1,back48,readStored]

def job (s : Cpu) (sent : Nat) : Copy.WordJob :=
  ⟨1,0,word (used s),word sent,0,word (used s) - word sent⟩

theorem jobEq (e : Boundary r τ b s q l) {sent : Nat} (fit : sent ≤ used s) :
    (job s sent).toJob = ShellMove.job (used s) sent := by
  have hi := e.limit
  simp only [job,Copy.WordJob.toJob,ShellMove.job,word,BitVec.toNat_ofNat,
    BitVec.toNat_sub_of_le (show word sent ≤ word (used s) by
      simp only [word,BitVec.le_def,BitVec.toNat_ofNat];omega)]
  congr 1 <;> omega

theorem moveCall (e : Boundary r τ b s q l) (linked : Linked r τ b s q l)
    (safe : Stable (owned τ s q) s.mem u.mem)
    {sent : Nat} (fit : sent ≤ used s)
    (st : AtChild s (moveBase b) (b+190) x d err u)
    (p0 : u.regs.rdi = desc s) (p1 : u.regs.rsi = desc s)
    (p2 : u.regs.rdx = payload s)
    (eq : u.mem = moveArgs s m (word sent) (word (used s)) b) :
    Copy.X86_64.Entry (moveBase b) u 0 (used s) ∧
    (Copy.X86_64.readJob u).toJob = ShellMove.job (used s) sent := by
  obtain ⟨ip,live,_,stk,back,_⟩ := st
  have g := linked.moveAccess u safe stk back p0 p1 p2
  obtain ⟨a0,a1,a2,a3,a4,a5⟩ := moveFields eq
  have fields : Copy.X86_64.readJob u = job s sent := by
    unfold Copy.X86_64.readJob
    simp only [p0,a0,a1,a2,a3,a4,a5,job]
  have spec := (congrArg Copy.WordJob.toJob fields).trans (jobEq e fit)
  have bound := e.bounds
  have hp : (payload s).toNat = (context s).toNat+32 := by
    rw [payload,BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change (context s).toNat+32 < 2^64;omega)
  refine ⟨⟨?_,g.imageLoaded,live,g.codePC,g.canReturn,g.returnOutside,g.descriptorAligned,g.descriptorFit,g.stackAligned,g.stackFit,g.pointersDistinct,g.emptySourceSeparate,?_,?_,?_,g.codeSeparate,g.stackSeparate,g.descriptorSeparate⟩,spec⟩
  · change u.rip = moveBase b + 0#64
    rw [BitVec.add_zero,ip]
  · rw [fields];rfl
  · rw [fields];exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by have := e.limit;omega))
  ·
    rw [spec,p1,p2]
    have al := g.descriptorAligned
    rw [p0] at al
    exact ⟨al,by omega,by exact (desc s).isLt,by change (payload s).toNat + used s < 2^64;omega,.inr (.inr rfl)⟩

end Libp2p.ShellFlush.X86_64.MacOS
