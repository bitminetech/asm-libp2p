import Proofs.ShellAcceptOneX86_64MacOSNative
namespace Libp2p.ShellAcceptOne.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {τ : Word} {b : Word} {s t u v : Cpu} {m n : Mem} {fd : Word} {err : Code}

def launchPath : List (Fin 27) := [0, 1, 2, 3]

theorem launch (e : Boundary r τ b s) :
    ∃ u, Single r b s (launchTrace b s) u ∧ SocketReady r b u (request (listener s) (peerPtr s) (lengthPtr s)) ∧ Waiting s.mem τ s u (openPC b) (openRet b) := by
  have ok := startSaved e
  have im := loaded e ok.1
  have familyRead : (saved s).readSize .q (context s) = listener s :=
    (show Stable (body s) s.mem (saved s) from
      (show Stable (body s) s.mem s.mem from fun _ _ => rfl).word (fun _ a => a)).read
        (fun _ hit => (e.independent _ hit).1)
  have r0 := e.contextR
  have w0 := e.stack.2
  have w8 := e.push.2
  have target := e.openTarget
  have retOk : (pushed s (saved s) (openRet b)).readSize .q (outerLink s) = openRet b := readStored _ _ _
  simp [frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,outerLink,pushed,ret,saved,listener] at im familyRead r0 w0 w8 target retOk
  have all : ∃ u, Single r b s (launchTrace b s) u ∧
      u.rip = openPC b ∧ u.ms = none ∧ Kept s u ∧
      u.regs.rsp = outerLink s ∧ u.mem = (pushed s (saved s) (openRet b)) ∧ ret u = openRet b ∧
      u.regs.rdi = listener s ∧ u.regs.rsi = peerPtr s ∧ u.regs.rdx = lengthPtr s := by
    apply execute e (xs:=launchPath)
    simp [launchPath,launchTrace,Located, trace, roll, effect, Kept, permits, observationAt, instructions, sites, offsets,
      Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Value.uval,
      Value.isZero, Cpu.undefBit, Value.writeView, BitVec.add_assoc,
      (show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 2#64 = 2#64 by decide),
      frame,ret,word,BitVec.sub_eq_add_neg,
      frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,outerLink,pushed,ret,
      saved,e.codeImage,e.entry,e.live,(show Value.trunc .d 6#64 = 6#64 by decide),(show Value.trunc .d 17#64 = 17#64 by decide),listener,im,familyRead,peerPtr,lengthPtr,r0,w0,w8,target,retOk]
  obtain ⟨u,g,hp,hl,hk,hs,hm,hr,h0,h1,h2⟩ := all
  have h : Waiting s.mem τ s u (openPC b) (openRet b) :=
    ⟨hp,hl,hk,hs,by rw [hm];exact ok.push e _,hr⟩
  have length : u.mem.readSize .q (lengthPtr s) = 128 := by
    have peer := h.saved.2.2
    have stable : Stable (fun p => ¬peerArea s p) s.mem u.mem := by

      exact fun p hp => peer p (Classical.byContradiction hp)
    refine Eq.trans ?_ e.size
    exact stable.read fun _ hit outside => outside (.inr hit)
  refine ⟨u,g,⟨h.native e e.openCode,h0,h1,h2,length,?_⟩,h⟩
  exact ⟨e.addressW,e.lengthR,e.lengthW⟩

end Libp2p.ShellAcceptOne.X86_64.MacOS
