import Proofs.SlotX86_64Steps
import Proofs.ShellWsaEndX86_64Send
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.ShellWsaEnd.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u v : Cpu} {refs more : Nat} {rc : BitVec 32}

theorem nativeFrame (sent : Sent b s u) (reply : Reply u v rc refs more) :
    Stable (privateBytes s) s.mem v.mem := by
  intro a ha
  have shadow : ¬Region (u.regs.rsp+8) 32 a := by
    rw [sent.stack,link,BitVec.sub_add_cancel]
    exact fun h => ha (.inr h)
  rw [reply.changes _ shadow,sent.memory]
  have d : Stable (privateBytes s) s.mem s.mem := fun _ _ => rfl
  exact (d.word (v:=b+16) (p:=link s) (fun _ h => .inl h)) _ ha

theorem nonzero (w : Word) (af : Bool) (fl : Flags) :
    Cc.eval .ne (Flags.logic .d (w &&& 4294967295#64) af fl) =
      decide (w.setWidth 32 ≠ 0) := by
  have mask : w &&& 4294967295#64 = Slot.low32 w := Slot.X86_64.trunc_double w
  rw [mask]
  simp only [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Slot.X86_64.trunc_double,Slot.low32]
  apply Bool.eq_iff_iff.mpr
  simp
  constructor
  · intro h hz; apply h; rw [hz];rfl
  · intro h hz; apply h
    simpa using congrArg (BitVec.setWidth 32) hz

theorem runPhase {xs : List (Fin 11)} {es : List Observation} {post : Cpu → Prop}
    (e : Boundary r b s) (h : Located b v xs ∧ trace v xs = es ∧
      (∀ x ∈ es, permits r x) ∧ post (roll v xs)) :
    ∃ u, Segment r b v es u ∧ post u := by
  obtain ⟨l,tr,ok,fin⟩ := h
  subst es
  exact ⟨_,l.run e.code ok,fin⟩

def success : List (Fin 11) := [4,5,6,7,8,9,10]
def failure : List (Fin 11) := [4,5,6,9,10]

theorem receive (e : Boundary r b s) (sent : Sent b s u) (reply : Reply u v rc refs more) :
    ∃ t, Segment r b v (after b s rc) t ∧ Preserved s t ∧
      t.regs.rax = (reference refs rc).status ∧
      t.mem = if rc = 0 then v.mem.writeSize .q (field s) 0 else v.mem := by
  have pc := reply.resume.trans sent.resume
  have live := reply.live
  have stack : v.regs.rsp = s.regs.rsp - 40 := by
    rw [reply.stack,sent.stack,link,BitVec.sub_add_cancel];rfl
  have arg := reply.context.trans sent.context
  have outcome := reply.outcome
  have flag := nonzero v.regs.rax (v.oracle.bits v.oracle.cursor) v.flags
  rw [outcome] at flag
  have a := nativeFrame sent reply
  have z : Stable (owned s) s.mem v.mem := fun x hx => a x (fun hp => hx (.inl hp))
  have im := loaded e z
  have w := z.word (p:=field s) (v:=0) (fun _ h => Or.inr h)
  have im' := loaded e w
  have ra := z.read (p:=s.regs.rsp) (fun _ hp ho => (e.separate _ ho).2.1 hp)
  have ra' := w.read (p:=s.regs.rsp) (fun _ hp ho => (e.separate _ ho).2.1 hp)
  have validRet := e.canonicalRet
  have dest : canonical (b+35#64) = true := e.targets 35 (by decide)
  have store := e.fieldW
  have read := e.retR
  obtain ⟨bx,bp,r12,r13,r14,r15,fs,gs,fp⟩ := reply.keep
  obtain ⟨bx',bp',r12',r13',r14',r15',fs',gs',fp'⟩ := sent.kept
  simp [field,ret,BitVec.sub_eq_add_neg] at store im' ra' stack validRet
  by_cases h : rc = 0
  · apply runPhase e (xs:=success)
    simp [success,after,exitTrace,Preserved,reference,Located, trace, roll, effect, Kept, permits, observationAt, instructions, sites, offsets,
      Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Value.uval,
      Value.isZero, Cpu.undefBit, Value.writeView, BitVec.add_assoc,
      (show Value.trunc .d 514#64 = 514#64 by decide),
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 8#64 = 8#64 by decide),
      frame,link,field,ret,word,api,BitVec.sub_eq_add_neg,
      pc,live,stack,arg,outcome,flag,h,im,im',ra',validRet,store,read,
      bx,bp,r12,r13,r14,r15,fs,gs,fp,bx',bp',r12',r13',r14',r15',fs',gs',fp']
  · have nz : ¬rc = 0#32 := h
    have taken : Cc.eval .ne (Flags.logic .d (v.regs.rax &&& 4294967295#64) (v.oracle.bits v.oracle.cursor) v.flags) = true := flag.trans (decide_eq_true h)
    apply runPhase e (xs:=failure)
    simp [failure,after,exitTrace,Preserved,reference,Located, trace, roll, effect, Kept, permits, observationAt, instructions, sites, offsets,
      Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Value.uval,
      Value.isZero, Cpu.undefBit, Value.writeView, BitVec.add_assoc,
      (show Value.trunc .d 514#64 = 514#64 by decide),
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 8#64 = 8#64 by decide),
      frame,link,field,ret,word,api,BitVec.sub_eq_add_neg,
      pc,live,stack,arg,outcome,taken,nz,h,im,ra,validRet,read,dest,
      bx,bp,r12,r13,r14,r15,fs,gs,fp,bx',bp',r12',r13',r14',r15',fs',gs',fp']

def inactive : List (Fin 11) := [0,1,2,8,9,10]

theorem skip (e : Boundary r b s) (h : initial s = 0) :
    ∃ t, Segment r b s (skipped b s) t ∧ Preserved s t ∧ t.regs.rax = 0 ∧ t.mem = s.mem := by
  have dest : canonical (b+33#64) = true := e.targets 33 (by decide)
  have validRet := e.canonicalRet
  have f := e.fieldR
  simp [initial,field] at h
  simp [field] at f
  unfold ret at validRet
  apply runPhase e (xs:=inactive)
  simp [inactive,skipped,prefixTrace,exitTrace,Preserved,eqFlag,h,f,e.retR,validRet,dest,
      e.entry,e.live,e.codeImage,Located, trace, roll, effect, Kept, permits, observationAt, instructions, sites, offsets,
      Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Value.uval,
      Value.isZero, Cpu.undefBit, Value.writeView, BitVec.add_assoc,
      (show Value.trunc .d 514#64 = 514#64 by decide),
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 8#64 = 8#64 by decide),
      frame,link,field,ret,word,api,BitVec.sub_eq_add_neg]

end Libp2p.ShellWsaEnd.X86_64
