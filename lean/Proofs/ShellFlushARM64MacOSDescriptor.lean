import Proofs.ShellFlushARM64MacOSChild
namespace Libp2p.ShellFlush.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {τ : Word} {q : ShellConnEvent.Request} {l : ShellDrop.Lease}


variable {x d err : Word}

theorem moveFields (eq : u.mem = moveArgs s m x d) :
    u.mem.read64 (desc s+0) = 1 ∧
    u.mem.read64 (desc s+8) = 0 ∧
    u.mem.read64 (desc s+16) = d ∧
    u.mem.read64 (desc s+24) = x ∧
    u.mem.read64 (desc s+32) = 0 ∧
    u.mem.read64 (desc s+40) = d-x := by
  have sep96_104 := skipWord (frame s) 96 104 (by decide) (by decide) (by decide)
  have sep96_112 := skipWord (frame s) 96 112 (by decide) (by decide) (by decide)
  have sep96_120 := skipWord (frame s) 96 120 (by decide) (by decide) (by decide)
  have sep96_128 := skipWord (frame s) 96 128 (by decide) (by decide) (by decide)
  have sep96_136 := skipWord (frame s) 96 136 (by decide) (by decide) (by decide)
  have sep104_112 := skipWord (frame s) 104 112 (by decide) (by decide) (by decide)
  have sep104_120 := skipWord (frame s) 104 120 (by decide) (by decide) (by decide)
  have sep104_128 := skipWord (frame s) 104 128 (by decide) (by decide) (by decide)
  have sep104_136 := skipWord (frame s) 104 136 (by decide) (by decide) (by decide)
  have sep112_120 := skipWord (frame s) 112 120 (by decide) (by decide) (by decide)
  have sep112_128 := skipWord (frame s) 112 128 (by decide) (by decide) (by decide)
  have sep112_136 := skipWord (frame s) 112 136 (by decide) (by decide) (by decide)
  have sep120_128 := skipWord (frame s) 120 128 (by decide) (by decide) (by decide)
  have sep120_136 := skipWord (frame s) 120 136 (by decide) (by decide) (by decide)
  have sep128_136 := skipWord (frame s) 128 136 (by decide) (by decide) (by decide)
  simp [word] at sep96_104 sep96_112 sep96_120 sep96_128 sep96_136 sep104_112 sep104_120 sep104_128 sep104_136 sep112_120 sep112_128 sep112_136 sep120_128 sep120_136 sep128_136
  rw [eq]
  simp [word,desc,store,BitVec.add_assoc,moveArgs,move1,move2,move3,move4,move5,move6,sep96_104,sep96_112,sep96_120,sep96_128,sep96_136,sep104_112,sep104_120,sep104_128,sep104_136,sep112_120,sep112_128,sep112_136,sep120_128,sep120_136,sep128_136,readWordWrite]

theorem notifyFields (eq : u.mem = notifyArgs s m q x) :
    u.mem.read64 (desc s+0) = 5 ∧
    u.mem.read64 (desc s+8) = q.handle ∧
    u.mem.read64 (desc s+16) = x := by
  have sep96_104 := skipWord (frame s) 96 104 (by decide) (by decide) (by decide)
  have sep96_112 := skipWord (frame s) 96 112 (by decide) (by decide) (by decide)
  have sep104_112 := skipWord (frame s) 104 112 (by decide) (by decide) (by decide)
  simp [word] at sep96_104 sep96_112 sep104_112
  rw [eq]
  simp [word,desc,store,BitVec.add_assoc,notifyArgs,notify1,notify2,notify3,sep96_104,sep96_112,sep104_112,readWordWrite]

theorem dropFields (eq : u.mem = dropArgs s m err) :
    u.mem.read64 (desc s+0) = err := by
  rw [eq]
  simp [word,desc,store,BitVec.add_assoc,dropArgs,drop1,readWordWrite]

def job (s : State) (sent : Nat) : Copy.WordJob :=
  ⟨1,0,word (used s),word sent,0,word (used s) - word sent⟩

theorem jobEq (e : Boundary τ b s q l) {sent : Nat} (fit : sent ≤ used s) :
    (job s sent).toJob = ShellMove.job (used s) sent := by
  have hi := e.limit
  simp only [job,Copy.WordJob.toJob,ShellMove.job,word,BitVec.toNat_ofNat,
    BitVec.toNat_sub_of_le (show word sent ≤ word (used s) by
      simp only [word,BitVec.le_def,BitVec.toNat_ofNat];omega)]
  congr 1 <;> omega

theorem moveCall (e : Boundary τ b s q l) (linked : Linked τ b s q l)
    (safe : Stable (owned τ s q) s.mem u.mem)
    {sent : Nat} (fit : sent ≤ used s)
    (st : AtChild s (moveBase b) (b+188) x d err u)
    (p0 : u.readReg64 .x0 = desc s) (p1 : u.readReg64 .x1 = desc s)
    (p2 : u.readReg64 (.gpr 2) = payload s)
    (eq : u.mem = moveArgs s m (word sent) (word (used s))) :
    Copy.ARM64.Entry (moveBase b) u 0 (used s) ∧
    (Copy.ARM64.readJob u).toJob = ShellMove.job (used s) sent := by
  obtain ⟨ip,live,_,stk,back,_⟩ := st
  have g := linked.moveAccess u safe stk back p0 p1 p2
  obtain ⟨a0,a1,a2,a3,a4,a5⟩ := moveFields eq
  have fields : Copy.ARM64.readJob u = job s sent := by
    unfold Copy.ARM64.readJob Copy.ARM64.descriptorWord
    simp only [p0,a0,a1,a2,a3,a4,a5,job]
  have spec := (congrArg Copy.WordJob.toJob fields).trans (jobEq e fit)
  have bound := e.bounds
  have hp : (payload s).toNat = (context s).toNat+32 := by
    rw [payload,BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change (context s).toNat+32 < 2^64;omega)
  refine ⟨⟨?_,g.image,live,g.descriptorAlignment,g.descriptorFit,g.stackAlignment,?_,g.distinct,g.emptySeparate,?_,?_,g.descriptorRead,g.buffers,g.returnOutside⟩,spec⟩
  · change u.pc = moveBase b + 0#64
    rw [BitVec.add_zero,ip]
  · change u.readReg64 .x2 = payload s at p2
    rw [spec,p1,p2]
    have al := g.descriptorAlignment
    rw [p0] at al
    exact ⟨al,by omega,by exact (desc s).isLt,by change (payload s).toNat + used s < 2^64;omega,.inr (.inr rfl)⟩
  · rw [fields];rfl
  · rw [fields];exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by have := e.limit;omega))

end Libp2p.ShellFlush.ARM64.MacOS
