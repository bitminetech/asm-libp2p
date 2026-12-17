import Proofs.ShellPrepareX86_64Control
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.ShellPrepare.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u v : Cpu} {first : Bool} {rc err : Code} {mode prior : ShellFcntl.Flags} {last : Option Code}

theorem execute {xs : List (Fin 32)} {es : List Observation} {post : Cpu → Prop}
    (e : Boundary r b s) (h : Located b v xs ∧ trace v xs = es ∧
      (∀ x ∈ es, permits r x) ∧ post (roll v xs)) :
    ∃ u, Single r b v es u ∧ post u := by
  obtain ⟨l,tr,ok,o⟩ := h
  subst es
  have g := l.run e.code ok
  exact ⟨_,⟨g,fun _ other => segment_unique other g rfl⟩,o⟩

def outbound : List (Fin 32) := [0,1,2,3,4,5,6]

theorem start (e : Boundary r b s) :
    ∃ u, Single r b s (leading b s true) u ∧ AtCall b s true u := by
  have im1 := loaded e (argOK s)
  have im2 := loaded e (saveOK s)
  have target := e.childTargets 0 (by decide)
  have a := (e.stack (frame s) (by simp)).2
  have o := (e.stack (frame s+8) (by simp)).2
  have l := (e.stack (link s) (by simp)).2
  have retOk : (pushed s (saved s) (b+29)).readSize .q (link s) = b+29 := readStored _ _ _
  simp [word,pushed,saved,savedArg,frame,link,child,requestPtr,output,
    BitVec.sub_eq_add_neg,BitVec.add_assoc] at im1 im2 target a o l retOk
  have all : ∃ u, Single r b s (leading b s true) u ∧
      u.rip = child b ∧ u.ms = none ∧ Retained s u ∧
      u.regs.rsp = link s ∧ u.mem = pushed s (saved s) (b+29) ∧
      ShellFcntl.X86_64.socketPtr u = requestPtr s ∧ ShellFcntl.X86_64.commandPtr u = requestPtr s+8 ∧
      ShellFcntl.X86_64.valuePtr u = requestPtr s+16 ∧ ShellFcntl.X86_64.output u = output s ∧
      ShellFcntl.X86_64.ret u = b+29 := by
    apply execute e (xs:=outbound)
    simp [outbound,leading,beginCall,Retained,saved,savedArg,pushed,Located, trace, roll, effect, Kept, permits, observationAt, instructions, sites, offsets,
      Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Value.uval,
      Value.isZero, Cpu.undefBit, Value.writeView, BitVec.add_assoc,
      (show Value.trunc .d 514#64 = 514#64 by decide),
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 8#64 = 8#64 by decide),
      frame,link,requestPtr,output,resume,child,ret,word,api,BitVec.sub_eq_add_neg,ShellFcntl.X86_64.socketPtr,ShellFcntl.X86_64.commandPtr,ShellFcntl.X86_64.valuePtr,ShellFcntl.X86_64.output,ShellFcntl.X86_64.ret,
      e.entry,e.live,e.codeImage,im1,im2,retOk,target,a,o,l]
  obtain ⟨u,seg,pc',live',keep',stack',mem,arg,cmd,val,dst,ret⟩ := all
  refine ⟨u,seg,pc',live',keep',stack',?_,arg,cmd,val,dst,ret⟩
  rw [mem]
  exact (startSaved s).push e _

end Libp2p.ShellPrepare.X86_64
