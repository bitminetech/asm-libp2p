import Requirements.ShellPrepareARM64Equal
import Proofs.ShellPrepareARM64Entry
import Proofs.PeerEvictARM64Memory
import Models.ShellPrepareARM64Contract
namespace Libp2p.ShellPrepare.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u v : State} {m n : Memory} {first : Bool} {rc err : Code} {mode prior : ShellFcntl.Flags} {last : Option Code}

structure Returned (b : Word) (s : State) (first : Bool) (rc : Code) (t : State) : Prop where
  pc : t.pc = resume b first
  live : t.status = .Running
  stack : t.sp = frame s
  kept : Retained s t
  saved : Saved s t.mem
  result : t.mem.read64 (output s) = rc.setWidth 64

theorem retain (h : Retained s u) (g : Kept u t) : Retained s t := by
  refine ⟨fun i lo hi => (g.1 i lo (by omega)).trans (h.1 i lo hi),
    fun i lo hi => (g.2.1 i lo hi).trans (h.2.1 i lo hi),g.2.2.trans h.2.2⟩

theorem call {x : State} {old : Options} {post : Post} {next : Options → Conversation} {n : Nat}
    (e : Boundary b s) (lead : Single b x (leading b s first) u) (h : AtCall b s first u)
    (k : ∀ y rc err, Returned b s first rc y →
      let ans := change (fd s) first old rc err
      Runs b s post y ans.options ans.error
        (if rc = 0 then next ans.options else .done ans)
        (if first && rc != 0 then .nonblock else .cloexec) (n + cost b s first)) :
    Runs b s post x old none (control (fd s) first old next)
      (if first then .nonblock else .cloexec) n := by
  have entry := enter e h
  have op := invocation e h
  obtain ⟨a,pre,ready,sent⟩ := ShellFcntl.ARM64.send entry
  rw [op] at ready
  have tr0 : ShellFcntl.ARM64.before (child b) u = childBefore (child b) s first := by
    simp only [ShellFcntl.ARM64.before,childBefore,ShellFcntl.ARM64.frame,h.stack,h.socket,h.cmd,h.val]
  have tr1 : ShellFcntl.ARM64.after (child b) u = childAfter (child b) s := by
    simp only [ShellFcntl.ARM64.after,childAfter,ShellFcntl.ARM64.frame,h.stack,h.out]
  rw [tr0] at pre
  refine Runs.control lead entry op pre ready (fun z g => ShellFcntl.ARM64.segment_unique g pre rfl) ?_ ?_
  · intro w rc err mode last reply
    rw [← op] at reply
    obtain ⟨y,seg,abi,out,foot,_⟩ := ShellFcntl.ARM64.complete entry sent reply
    rw [tr1] at seg
    exact ⟨y,seg,fun _ g => ShellFcntl.ARM64.segment_unique g seg rfl,abi,out,foot⟩
  · intro w rc err mode last y reply seg
    rw [← op] at reply
    obtain ⟨z,g,abi,status,mem⟩ := ShellFcntl.ARM64.receive entry sent reply
    rw [tr1] at g
    have eq := ShellFcntl.ARM64.segment_unique seg g rfl
    subst y
    have stay := ShellFcntl.ARM64.resultFrame sent reply
    have saved : Saved s z.mem := by
      rw [mem]
      apply h.saved.next e
      exact ShellFcntl.ARM64.widen stay (footprint h)
    have done : Returned b s first rc z := by
      obtain ⟨kept,pc,stack,live⟩ := abi
      refine ⟨pc.trans h.ret,live,?_,retain h.keep kept,saved,?_⟩
      · exact stack.trans h.stack
      · rw [mem,← h.out]
        exact readWordWrite _ _ _
    have setting : mode = (change (fd s) first old rc err).options.descriptor := by
      rw [reply.setting,op]
      by_cases hz : rc = 0 <;> simp [change,ShellFcntl.reference,hz]
    have error : last = (change (fd s) first old rc err).error := reply.error
    rw [setting,error]
    exact k z rc err done

end Libp2p.ShellPrepare.ARM64
