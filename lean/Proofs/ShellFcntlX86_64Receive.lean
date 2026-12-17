import Proofs.SlotX86_64Steps
import Proofs.ShellFcntlX86_64Send
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.ShellFcntl.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u v : Cpu} {rc err : BitVec 32} {prior mode : ShellFcntl.Flags} {last : Option (BitVec 32)}

theorem runPhase {xs : List (Fin 13)} {es : List Observation} {post : Cpu → Prop}
    (e : Boundary r b s) (h : Located b v xs ∧ trace v xs = es ∧
      (∀ x ∈ es, permits r x) ∧ post (roll v xs)) :
    ∃ u, Segment r b v es u ∧ post u := by
  obtain ⟨l,tr,ok,fin⟩ := h
  subst es
  exact ⟨_,l.run e.code ok,fin⟩

def inbound : List (Fin 13) := [7,8,9,10,11,12]

def result (s v : Cpu) (rc : BitVec 32) :=
  v.mem.writeSize .q (output s) (rc.setWidth 64)

theorem nativeFrame (sent : Sent b s u) (reply : Reply u v rc err (initial s) prior mode last) :
    Stable (privateBytes s) s.mem v.mem := by
  rw [reply.changes,sent.memory]
  exact stable2 b s

theorem resultFrame (sent : Sent b s u) (reply : Reply u v rc err (initial s) prior mode last) :
    Stable (owned s) s.mem (result s v rc) :=
  (broad (nativeFrame sent reply)).word (fun _ hp => .inr hp)

theorem receive (e : Boundary r b s) (sent : Sent b s u) (reply : Reply u v rc err (initial s) prior mode last) :
    ∃ t, Segment r b v (after b s) t ∧ Preserved s t ∧
      t.regs.rax = 0 ∧ t.mem = result s v rc := by
  have pc := reply.resume.trans sent.resume
  have live := reply.live
  have stack : v.regs.rsp = frame s := by rw [reply.stack,sent.stack,link,BitVec.sub_add_cancel]
  have mask : v.regs.rax &&& 4294967295#64 = rc.setWidth 64 :=
    (Slot.X86_64.trunc_double v.regs.rax).trans (congrArg (BitVec.setWidth 64) reply.outcome)
  have clear : Value.trunc .d (rc.setWidth 64) = rc.setWidth 64 := by
    simp [Slot.X86_64.trunc_double,Slot.low32,BitVec.setWidth_setWidth_of_le]
  have im0 := loaded e (broad (nativeFrame sent reply))
  have z := resultFrame sent reply
  have im := loaded e z
  have ra := z.read (p:=s.regs.rsp) (fun _ hp ho => (e.separate _ ho).2.1 hp)
  have out : v.mem.readSize .q (frame s) = output s := by
    rw [reply.changes,sent.memory]
    exact stackValue b s
  have validRet := e.canonicalRet
  have read := e.retR
  have slot := e.slot.1
  have write := e.outW
  obtain ⟨bx,bp,r12,r13,r14,r15,fs,gs,fp⟩ := reply.keep
  obtain ⟨bx',bp',r12',r13',r14',r15',fs',gs',fp'⟩ := sent.kept
  simp [result,output,frame,ret,BitVec.sub_eq_add_neg] at stack validRet out slot write im ra
  apply runPhase e (xs:=inbound)
  simp [inbound,after,Preserved,result,Located, trace, roll, effect, Kept, permits, observationAt, instructions, sites, offsets,
      Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Value.uval,
      Value.isZero, Cpu.undefBit, Value.writeView, BitVec.add_assoc,
      (show Value.trunc .d 514#64 = 514#64 by decide),
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 8#64 = 8#64 by decide),
      frame,link,socketPtr,commandPtr,valuePtr,output,initial,request,ret,word,api,BitVec.sub_eq_add_neg,
      pc,live,stack,mask,clear,im0,im,ra,validRet,read,slot,write,out,
      bx,bp,r12,r13,r14,r15,fs,gs,fp,bx',bp',r12',r13',r14',r15',fs',gs',fp']

end Libp2p.ShellFcntl.X86_64
