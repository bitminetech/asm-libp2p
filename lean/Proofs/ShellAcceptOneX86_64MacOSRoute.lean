import Proofs.ShellAcceptOneX86_64MacOSOpen
namespace Libp2p.ShellAcceptOne.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {τ : Word} {b : Word} {s t u v : Cpu} {m n : Mem} {fd : Word} {err : Code} {snapshot : Mem}

def acceptPath : List (Fin 27) := [11, 12, 13, 14]

theorem acceptSetup (e : Boundary r τ b s) (h : Resumed snapshot τ s v (SetupRet b))
    (value : v.mem.readSize .q (context s) = fd) (test : v.mem.readSize .q (context s+40) = 0) :
    ∃ u, Single r b v (acceptTrace b s) u ∧ Resumed snapshot τ s u (exitPC b) ∧ u.mem.readSize .q (context s) = fd := by
  have alive := h.live
  have im := loaded e h.saved.1
  have start := h.pc
  have stack := h.stack
  have savedCtx := h.saved.2.1
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := h.keep
  have slotR := e.stack.1
  have push := e.push.2
  have stored : Stored snapshot τ s v.mem fd := ⟨h.saved,value⟩
  have r0 := e.setup.outR
  unfold Setup.output at r0
  have jump := e.targets 85 (by decide)
  simp [frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,outerLink,pushed,ret] at start stack savedCtx slotR push test r0 jump
  have all : ∃ u, Single r b v (acceptTrace b s) u ∧
      u.rip = exitPC b ∧ u.ms = none ∧ Kept s u ∧
      u.regs.rsp = frame s ∧ u.mem = v.mem := by
    apply execute e (xs:=acceptPath)
    simp [acceptPath,acceptTrace,Located, trace, roll, effect, Kept, permits, observationAt, instructions, sites, offsets,
      Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Value.uval,
      Value.isZero, Cpu.undefBit, Value.writeView, BitVec.add_assoc,
      (show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 2#64 = 2#64 by decide),
      frame,ret,word,BitVec.sub_eq_add_neg,
      frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,outerLink,pushed,ret,
      alive,im,start,stack,savedCtx,slotR,k0,k1,k2,k3,k4,k5,k6,k7,k8,push,test,r0,jump,Cc.eval,Flags.logic,Flags.fromResult]
  obtain ⟨u,g,hp,hl,hk,hs,hm⟩ := all
  have keep : Stored snapshot τ s u.mem fd := by
    rw [hm]
    exact stored
  exact ⟨u,g,⟨hp,hl,hk,hs,keep.1⟩,keep.2⟩

def denyPath : List (Fin 27) := [11, 12, 13, 14, 15]

theorem denySetup (e : Boundary r τ b s) (h : Resumed snapshot τ s v (SetupRet b))
    (value : v.mem.readSize .q (context s) = fd) (test : v.mem.readSize .q (context s+40) ≠ 0) :
    ∃ u, Single r b v (denyTrace b s) u ∧ Waiting snapshot τ s u (errorPC b) (errorRet b) ∧ u.mem.readSize .q (context s) = fd := by
  have alive := h.live
  have im := loaded e h.saved.1
  have start := h.pc
  have stack := h.stack
  have savedCtx := h.saved.2.1
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := h.keep
  have slotR := e.stack.1
  have push := e.push.2
  have stored : Stored snapshot τ s v.mem fd := ⟨h.saved,value⟩
  have r0 := e.setup.outR
  unfold Setup.output at r0
  have retOk : (pushed s (v.mem) (errorRet b)).readSize .q (outerLink s) = errorRet b := readStored _ _ _
  have target := e.errorTarget
  have jump := e.targets 85 (by decide)
  simp [frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,outerLink,pushed,ret] at start stack savedCtx slotR push test r0 retOk target jump
  have all : ∃ u, Single r b v (denyTrace b s) u ∧
      u.rip = errorPC b ∧ u.ms = none ∧ Kept s u ∧
      u.regs.rsp = outerLink s ∧ u.mem = (pushed s (v.mem) (errorRet b)) ∧ ret u = errorRet b := by
    apply execute e (xs:=denyPath)
    simp [denyPath,denyTrace,Located, trace, roll, effect, Kept, permits, observationAt, instructions, sites, offsets,
      Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Value.uval,
      Value.isZero, Cpu.undefBit, Value.writeView, BitVec.add_assoc,
      (show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 2#64 = 2#64 by decide),
      frame,ret,word,BitVec.sub_eq_add_neg,
      frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,outerLink,pushed,ret,
      alive,im,start,stack,savedCtx,slotR,k0,k1,k2,k3,k4,k5,k6,k7,k8,push,test,r0,retOk,target,jump,Cc.eval,Flags.logic,Flags.fromResult]
  obtain ⟨u,g,hp,hl,hk,hs,hm,hr⟩ := all
  have keep : Stored snapshot τ s u.mem fd := by
    rw [hm]
    exact stored.push e _
  exact ⟨u,g,⟨hp,hl,hk,hs,keep.1,hr⟩,keep.2⟩

end Libp2p.ShellAcceptOne.X86_64.MacOS
