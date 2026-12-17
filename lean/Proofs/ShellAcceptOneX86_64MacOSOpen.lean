import Proofs.ShellAcceptOneX86_64MacOSLaunch
namespace Libp2p.ShellAcceptOne.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {τ : Word} {b : Word} {s t u v : Cpu} {m n : Mem} {fd : Word} {err : Code} {snapshot : Mem}


theorem sentinel (fd : Word) (f : Flags) :
    Cc.eval .e (Flags.sub .q fd 18446744073709551615#64 f) = decide (fd = invalid) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,invalid,Value.trunc,Size.mask]
  constructor
  · intro h
    have mask (v : Word) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
    rw [mask,mask] at h
    have g := congrArg (fun x : Word => x + 18446744073709551615#64) h
    simpa [BitVec.sub_eq_add_neg,BitVec.add_assoc] using g
  · rintro rfl;decide

def admitPath : List (Fin 27) := [4, 5, 6, 7, 8, 9, 10]

theorem admitHandle (e : Boundary r τ b s) (h : Resumed snapshot τ s v (openRet b))
    (test : returned v ≠ invalid) :
    ∃ u, Single r b v (admitTrace b s) u ∧ AtSetup snapshot τ b s u (returned v) := by
  have alive := h.live
  have im := loaded e h.saved.1
  have start := h.pc
  have stack := h.stack
  have savedCtx := h.saved.2.1
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := h.keep
  have slotR := e.stack.1
  have push := e.push.2
  have st := h.saved.store e (returned v)
  have im1 := loaded e st.1.1
  change ImageLoaded b (v.mem.writeSize .q (context s) (returned v)) at im1
  have retOk : (pushed s (v.mem.writeSize .q (context s) (returned v)) (SetupRet b)).readSize .q (outerLink s) = SetupRet b := readStored _ _ _
  have w0 := e.contextW
  have target := e.setup.targets 0 (by decide)
  have jump := e.targets 54 (by decide)
  simp [frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,outerLink,pushed,ret,returned] at start stack savedCtx slotR push im1 w0 retOk target jump test
  have all : ∃ u, Single r b v (admitTrace b s) u ∧
      u.rip = SetupPC b ∧ u.ms = none ∧ Kept s u ∧
      u.regs.rsp = outerLink s ∧ u.mem = (pushed s (v.mem.writeSize .q (context s) (returned v)) (SetupRet b)) ∧ ret u = SetupRet b ∧
      u.regs.rdi = context s ∧ u.regs.rsi = context s+40 := by
    apply execute e (xs:=admitPath)
    simp [admitPath,admitTrace,Located, trace, roll, effect, Kept, permits, observationAt, instructions, sites, offsets,
      Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Value.uval,
      Value.isZero, Cpu.undefBit, Value.writeView, BitVec.add_assoc,
      (show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 2#64 = 2#64 by decide),
      frame,ret,word,BitVec.sub_eq_add_neg,
      frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,outerLink,pushed,ret,
      alive,im,start,stack,savedCtx,slotR,k0,k1,k2,k3,k4,k5,k6,k7,k8,push,sentinel,returned,test,im1,w0,retOk,target,jump]
  obtain ⟨u,g,hp,hl,hk,hs,hm,hr,arg,out⟩ := all
  have stored : Stored snapshot τ s u.mem (returned v) := by
    rw [hm]
    exact st.push e _
  exact ⟨u,g,hp,hl,hk,hs,stored,arg,hr,out⟩

def rejectPath : List (Fin 27) := [4, 5, 6, 7, 8, 15]

theorem rejectHandle (e : Boundary r τ b s) (h : Resumed snapshot τ s v (openRet b))
    (test : returned v = invalid) :
    ∃ u, Single r b v (rejectTrace b s) u ∧ Waiting snapshot τ s u (errorPC b) (errorRet b) ∧ u.mem.readSize .q (context s) = invalid := by
  have alive := h.live
  have im := loaded e h.saved.1
  have start := h.pc
  have stack := h.stack
  have savedCtx := h.saved.2.1
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := h.keep
  have slotR := e.stack.1
  have push := e.push.2
  have st := h.saved.store e (returned v)
  have im1 := loaded e st.1.1
  change ImageLoaded b (v.mem.writeSize .q (context s) (returned v)) at im1
  have retOk : (pushed s (v.mem.writeSize .q (context s) (returned v)) (errorRet b)).readSize .q (outerLink s) = errorRet b := readStored _ _ _
  have w0 := e.contextW
  have target := e.errorTarget
  have jump := e.targets 54 (by decide)
  rw [test] at im1 retOk
  simp [frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,outerLink,pushed,ret,returned] at start stack savedCtx slotR push im1 w0 retOk target jump test
  have all : ∃ u, Single r b v (rejectTrace b s) u ∧
      u.rip = errorPC b ∧ u.ms = none ∧ Kept s u ∧
      u.regs.rsp = outerLink s ∧ u.mem = (pushed s (v.mem.writeSize .q (context s) (returned v)) (errorRet b)) ∧ ret u = errorRet b := by
    apply execute e (xs:=rejectPath)
    simp [rejectPath,rejectTrace,Located, trace, roll, effect, Kept, permits, observationAt, instructions, sites, offsets,
      Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Value.uval,
      Value.isZero, Cpu.undefBit, Value.writeView, BitVec.add_assoc,
      (show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 2#64 = 2#64 by decide),
      frame,ret,word,BitVec.sub_eq_add_neg,
      frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,outerLink,pushed,ret,
      alive,im,start,stack,savedCtx,slotR,k0,k1,k2,k3,k4,k5,k6,k7,k8,push,sentinel,returned,test,im1,w0,retOk,target,jump]
  obtain ⟨u,g,hp,hl,hk,hs,hm,hr⟩ := all
  have stored : Stored snapshot τ s u.mem (returned v) := by
    rw [hm]
    exact st.push e _
  exact ⟨u,g,⟨hp,hl,hk,hs,stored.1,hr⟩,stored.2.trans test⟩

end Libp2p.ShellAcceptOne.X86_64.MacOS
