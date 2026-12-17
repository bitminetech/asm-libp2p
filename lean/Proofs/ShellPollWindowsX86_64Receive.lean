import Proofs.ShellPollWindowsX86_64Delay
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.ShellPollWindows.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u v : Cpu} {rc : BitVec 32}

theorem runPhase {xs : List (Fin 18)} {es : List Observation} {post : Cpu → Prop}
    (e : Boundary r b s) (h : Located b v xs ∧ trace v xs = es ∧
      (∀ x ∈ es, permits r x) ∧ post (roll v xs)) :
    ∃ u, Segment r b v es u ∧ post u := by
  obtain ⟨l,tr,ok,fin⟩ := h
  subst es
  exact ⟨_,l.run e.code ok,fin⟩

def direct : List (Fin 18) := [7,8,12,13,14,15,16,17]
def delayed : List (Fin 18) := [11,12,13,14,15,16,17]

def result (s v : Cpu) (rc : BitVec 32) :=
  v.mem.writeSize .q (output s) (reference (initial s) rc).ready

theorem resultFrame (h : Returned s v) (rc : BitVec 32) :
    Stable (owned s) s.mem (result s v rc) :=
  h.frameOK.word (fun _ hit => .inr (.inr hit))

theorem receive (e : Boundary r b s) (h : Returned s v)
    (route : if rc.getLsbD 31 then v.rip = b+42 else
      v.rip = b+28 ∧ v.regs.rax.setWidth 32 = rc) :
    ∃ t, Segment r b v (after b s (rc.getLsbD 31)) t ∧ Preserved s t ∧
      t.regs.rax = 0 ∧ t.mem = result s v rc := by
  have im := loaded e h.frameOK
  have im' := loaded e (resultFrame h rc)
  have ra := (resultFrame h rc).read (p:=s.regs.rsp) (fun _ hp ho => (e.separate _ ho).2.1 hp)
  have out := (h.slot e 32 (by decide) (by decide) (.inl rfl)).trans (stackValues s).1
  have live := h.live
  have stack := h.stack
  have dest : canonical (b+44#64) = true := e.targets 44 (by decide)
  have validRet := e.canonicalRet
  have ptr := e.ptrSlot.1
  have w := e.outW
  have read := e.retR
  obtain ⟨bx,bp,r12,r13,r14,r15,fs,gs,fp⟩ := h.keep
  cases neg : rc.getLsbD 31
  case' false =>
    simp only [neg,Bool.false_eq_true,if_false] at route
    obtain ⟨pc,outcome⟩ := route
    have flag := signFlag v.regs.rax (v.oracle.bits v.oracle.cursor) v.flags
    rw [outcome,neg] at flag
    have mask : v.regs.rax &&& 4294967295#64 = rc.setWidth 64 :=
      (Slot.X86_64.trunc_double v.regs.rax).trans (congrArg (BitVec.setWidth 64) outcome)
    rw [mask] at flag
    apply runPhase e (xs:=direct)
  case' true =>
    simp only [neg,if_true] at route
    have pc := route
    apply runPhase e (xs:=delayed)
  all_goals
    have z : rc[31] = _ := neg
    simp [result,reference,z,initial,request,ret,output,countPtr,timeoutPtr,word,frame,
      BitVec.sub_eq_add_neg,BitVec.add_assoc] at im' ra out stack ptr w pc validRet
    simp [direct,delayed,after,Preserved,result,reference,Located, trace, roll, effect, Kept, permits, observationAt, instructions, sites, offsets,
      Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Value.uval,
      Value.isZero, Cpu.undefBit, Value.writeView, BitVec.add_assoc,
      (show Value.trunc .d 514#64 = 514#64 by decide),
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 8#64 = 8#64 by decide),
      frame,link,countPtr,timeoutPtr,output,request,initial,ret,word,api,BitVec.sub_eq_add_neg,
      Slot.X86_64.trunc_double,Slot.low32,pc,live,stack,out,im,im',ra,validRet,w,ptr,read,dest,
      bx,bp,r12,r13,r14,r15,fs,gs,fp, *]

end Libp2p.ShellPollWindows.X86_64
