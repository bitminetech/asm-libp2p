import Proofs.ShellAcceptOneX86_64MacOSRoute
namespace Libp2p.ShellAcceptOne.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {τ : Word} {b : Word} {s t u v : Cpu} {m n : Mem} {fd : Word} {err : Code} {snapshot : Mem}


theorem narrow (v : Word) : Value.trunc .d v = (v.setWidth 32).setWidth 64 := by
  exact Slot.X86_64.trunc_double v

theorem maskCode (c : Code) : c.setWidth 64 &&& 4294967295#64 = c.setWidth 64 := by
  simpa [Slot.low32] using Slot.X86_64.trunc_double (c.setWidth 64)

def abandonPath : List (Fin 27) := [16, 17, 18, 19, 20, 21, 22]

theorem abandonHandle (e : Boundary r τ b s) (h : Resumed snapshot τ s v (errorRet b))
    (value : v.mem.readSize .q (context s) = invalid)
    (reply : ErrorReply τ t v err) :
    ∃ u, Single r b v (abandonTrace τ b s) u ∧ Resumed snapshot τ s u (exitPC b) ∧ u.mem.readSize .q (context s) = (failed err).result := by
  have alive := h.live
  have im := loaded e h.saved.1
  have start := h.pc
  have stack := h.stack
  have savedCtx := h.saved.2.1
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := h.keep
  have slotR := e.stack.1
  have push := e.push.2
  have st := h.saved.store e (-(err.setWidth 64))
  have im1 := loaded e st.1.1
  have ptr := reply.2.1
  have error := reply.2.2
  have et := e.errnoRead
  have r0 := e.contextR
  have w0 := e.contextW
  have jump := e.targets 85 (by decide)
  simp [frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,outerLink,pushed,ret] at start stack savedCtx slotR push im1 r0 w0 value ptr error et jump
  have all : ∃ u, Single r b v (abandonTrace τ b s) u ∧
      u.rip = exitPC b ∧ u.ms = none ∧ Kept s u ∧
      u.regs.rsp = frame s ∧ u.mem = v.mem.writeSize .q (context s) (-(err.setWidth 64)) := by
    apply execute e (xs:=abandonPath)
    simp [abandonPath,abandonTrace,Located, trace, roll, effect, Kept, permits, observationAt, instructions, sites, offsets,
      Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Value.uval,
      Value.isZero, Cpu.undefBit, Value.writeView, BitVec.add_assoc,
      (show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 2#64 = 2#64 by decide),
      frame,ret,word,BitVec.sub_eq_add_neg,
      frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,outerLink,pushed,ret,
      alive,im,start,stack,savedCtx,slotR,k0,k1,k2,k3,k4,k5,k6,k7,k8,push,im1,r0,w0,value,ptr,error,et,jump,narrow,sentinel,maskCode]
  obtain ⟨u,g,hp,hl,hk,hs,hm⟩ := all
  have keep : Stored snapshot τ s u.mem (-(err.setWidth 64)) := by
    rw [hm]
    exact st
  exact ⟨u,g,⟨hp,hl,hk,hs,keep.1⟩,keep.2⟩

def releasePath : List (Fin 27) := [16, 17, 18, 19, 20, 21, 22, 23]

theorem releaseHandle (e : Boundary r τ b s) (h : Resumed snapshot τ s v (errorRet b))
    (value : v.mem.readSize .q (context s) = fd) (valid : fd ≠ invalid)
    (reply : ErrorReply τ t v err) :
    ∃ u, Single r b v (releaseTrace τ b s) u ∧ Waiting snapshot τ s u (closePC b) (closeRet b) ∧ u.regs.rdi = fd ∧ u.mem.readSize .q (context s) = (failed err).result := by
  have alive := h.live
  have im := loaded e h.saved.1
  have start := h.pc
  have stack := h.stack
  have savedCtx := h.saved.2.1
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := h.keep
  have slotR := e.stack.1
  have push := e.push.2
  have st := h.saved.store e (-(err.setWidth 64))
  have im1 := loaded e st.1.1
  have ptr := reply.2.1
  have error := reply.2.2
  have et := e.errnoRead
  have r0 := e.contextR
  have w0 := e.contextW
  have retOk : (pushed s (v.mem.writeSize .q (context s) (-(err.setWidth 64))) (closeRet b)).readSize .q (outerLink s) = closeRet b := readStored _ _ _
  have target := e.closeTarget
  have jump := e.targets 85 (by decide)
  simp [frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,outerLink,pushed,ret] at start stack savedCtx slotR push im1 r0 w0 value ptr error et retOk target jump
  have all : ∃ u, Single r b v (releaseTrace τ b s) u ∧
      u.rip = closePC b ∧ u.ms = none ∧ Kept s u ∧
      u.regs.rsp = outerLink s ∧ u.mem = (pushed s (v.mem.writeSize .q (context s) (-(err.setWidth 64))) (closeRet b)) ∧ ret u = closeRet b ∧ u.regs.rdi = fd := by
    apply execute e (xs:=releasePath)
    simp [releasePath,releaseTrace,Located, trace, roll, effect, Kept, permits, observationAt, instructions, sites, offsets,
      Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Value.uval,
      Value.isZero, Cpu.undefBit, Value.writeView, BitVec.add_assoc,
      (show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 2#64 = 2#64 by decide),
      frame,ret,word,BitVec.sub_eq_add_neg,
      frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,outerLink,pushed,ret,
      alive,im,start,stack,savedCtx,slotR,k0,k1,k2,k3,k4,k5,k6,k7,k8,push,im1,r0,w0,value,ptr,error,et,retOk,target,valid,jump,narrow,sentinel,maskCode]
  obtain ⟨u,g,hp,hl,hk,hs,hm,hr,arg⟩ := all
  have keep : Stored snapshot τ s u.mem (-(err.setWidth 64)) := by
    rw [hm]
    exact st.push e _
  exact ⟨u,g,⟨hp,hl,hk,hs,keep.1,hr⟩,arg,keep.2⟩

end Libp2p.ShellAcceptOne.X86_64.MacOS
