import Requirements.ShellPrepareX86_64Equal
import Proofs.ShellPrepareX86_64Entry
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

structure Returned (b : Word) (s : Cpu) (first : Bool) (rc : Code) (t : Cpu) : Prop where
  pc : t.rip = resume b first
  live : t.ms = none
  stack : t.regs.rsp = frame s
  kept : Retained s t
  saved : Saved s t.mem
  result : t.mem.readSize .q (output s) = rc.setWidth 64

theorem retain (h : Retained s u) (g : Kept u t) : Retained s t := by
  obtain ⟨a,b,c,d,e,f,g0,g1,i⟩ := h
  obtain ⟨j,k,l,m,n,o,p,q,r⟩ := g
  exact ⟨j.trans a,k.trans b,l.trans c,m.trans d,n.trans e,o.trans f,p.trans g0,q.trans g1,r.trans i⟩

theorem call {x : Cpu} {old : Options} {post : Post} {next : Options → Conversation} {n : Nat}
    (e : Boundary r b s) (lead : Single r b x (leading b s first) u) (h : AtCall b s first u)
    (k : ∀ y rc err, Returned b s first rc y →
      let ans := change (fd s) first old rc err
      Runs r b s post y ans.options ans.error
        (if rc = 0 then next ans.options else .done ans)
        (if first && rc != 0 then .nonblock else .cloexec) (n + cost b s first)) :
    Runs r b s post x old none (control (fd s) first old next)
      (if first then .nonblock else .cloexec) n := by
  have entry := enter e h
  have op := invocation e h
  obtain ⟨a,pre,ready,sent⟩ := ShellFcntl.X86_64.send entry
  rw [op] at ready
  have tr0 : ShellFcntl.X86_64.before (child b) u = childBefore (child b) s first := by
    simp only [ShellFcntl.X86_64.before,childBefore,ShellFcntl.X86_64.link,ShellFcntl.X86_64.frame,h.stack,h.socket,h.cmd,h.val]
  have tr1 : ShellFcntl.X86_64.after (child b) u = childAfter (child b) s := by
    simp only [ShellFcntl.X86_64.after,childAfter,ShellFcntl.X86_64.frame,h.stack,h.out]
  rw [tr0] at pre
  refine Runs.control lead entry op pre ready (fun z g => ShellFcntl.X86_64.segment_unique g pre rfl) ?_ ?_
  · intro w rc err mode last reply
    rw [← op] at reply
    obtain ⟨y,seg,abi,out,foot,_⟩ := ShellFcntl.X86_64.complete entry sent reply
    rw [tr1] at seg
    exact ⟨y,seg,fun _ g => ShellFcntl.X86_64.segment_unique g seg rfl,abi,out,foot⟩
  · intro w rc err mode last y reply seg
    rw [← op] at reply
    obtain ⟨z,g,abi,status,mem⟩ := ShellFcntl.X86_64.receive entry sent reply
    rw [tr1] at g
    have eq := ShellFcntl.X86_64.segment_unique seg g rfl
    subst y
    have stay := ShellFcntl.X86_64.resultFrame sent reply
    have saved : Saved s z.mem := by
      rw [mem]
      apply h.saved.next e
      exact fun p hp => stay p (fun g => hp (footprint h p g))
    have done : Returned b s first rc z := by
      obtain ⟨kept,pc,stack,live⟩ := abi
      refine ⟨pc.trans h.ret,live,?_,retain h.keep kept,saved,?_⟩
      · rw [stack,h.stack,link,BitVec.sub_add_cancel]
      · rw [mem,← h.out]
        exact readStored _ _ _
    have setting : mode = (change (fd s) first old rc err).options.descriptor := by
      rw [reply.setting,op]
      by_cases hz : rc = 0 <;> simp [change,ShellFcntl.reference,hz]
    have error : last = (change (fd s) first old rc err).error := reply.error
    rw [setting,error]
    exact k z rc err done

end Libp2p.ShellPrepare.X86_64
