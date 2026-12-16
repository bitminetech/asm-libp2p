import Proofs.OnStreamWriteARM64Select
namespace Libp2p.OnStreamWrite.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)
attribute [local instance] AppStream.ARM64.fixedPlacement AppStream.ARM64.fixedStream

theorem restore (e : CallBoundary b s q) (pc : t.pc = b+136) (live : t.status = .Running)
    (sp : t.sp = frame s) (other : ambient t = ambient {s with sp := frame s})
    (kept : StreamReset.ARM64.Kept s t)
    (st : Stable (owned s q) s.mem t.mem)
    (fp : t.mem.read64 (frame s) = s.readReg64 .x29)
    (lr : t.mem.read64 (frame s+8) = s.readReg64 .lr) :
    ∃ u, Part b s q exitPath t u ∧ Preserved s u ∧ ptr u = 0 ∧ u.mem = t.mem := by
  have g0 := st.2.1 _ _ (e.stack 0 (by decide)).1
  have g1 := st.2.1 _ _ (e.stack 8 (by decide)).1
  have d := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have im := loaded e st
  have back : frame s + 80#64 = s.sp := BitVec.sub_add_cancel _ _
  let tail : List (Fin 37) := [34,35,36]
  simp [State.spAligned,sp,State.readReg64,RegFile.read,word] at d lr fp g0 g1
  have loc : Located b t tail := by
    simp [tail,Located,scalar,State.setPC,State.writeReg64,allowed,address,r64,pc,live,sp,
      RegFile.read,RegFile.write,im,g0,g1,State.spAligned,d]
  have recd : trace b t tail = exitPath.map (event b s q) := by
    simp [tail,trace,exitPath,event,word,scalar,address,r64,State.setPC,State.writeReg64,RegFile.write,
      instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,pc,sp,State.readReg64]
  refine ⟨roll b t tail,by unfold Part; rw [← recd]; exact loc.run,⟨?_,?_,?_⟩,?_,rfl⟩
  · simp [tail,roll,scalar,address,r64,State.readReg64,RegFile.read,RegFile.write,State.setPC,State.writeReg64,sp,lr]
  · simp [ambient,sp] at other
    simpa [tail,roll,scalar,address,r64,State.setPC,State.writeReg64,ambient,sp,back] using other
  · intro j hj
    by_cases last : j = 31#5
    · subst j; rfl
    by_cases a : j = 29#5
    · subst j
      simp [tail,roll,scalar,address,r64,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,sp,fp]
    by_cases c : j = 30#5
    · subst j
      simp [tail,roll,scalar,address,r64,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,sp,lr]
    have prev := kept j hj a c last
    simp [State.readReg64,RegFile.read,last] at prev
    simp [tail,roll,scalar,address,r64,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,last,a,c,prev,show j ≠ 0#5 by intro g; subst j; contradiction]
  · simp [ptr,HeapFree.ARM64.ptr,tail,roll,scalar,address,r64,State.setPC,State.writeReg64,
      State.readReg64,RegFile.read,RegFile.write]


end Libp2p.OnStreamWrite.ARM64
