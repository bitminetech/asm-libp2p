import Proofs.ShellConnEventX86_64Equal
import Proofs.ShellFlushX86_64MacOSRelease
namespace Libp2p.ShellFlush.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {τ : Word} {q : ShellConnEvent.Request} {l : ShellDrop.Lease}


open ShellConnEvent

theorem returned {rights : ShellConnEvent.X86_64.Rights} {stop : Word} {tr : List Observation}
    (run : ShellConnEvent.X86_64.FirstReturn rights b stop u tr v) : v.rip = stop := by
  induction run with
  | done _ eq => exact eq
  | next _ _ _ _ _ _ _ ih => exact ih

theorem recordEvent {a : Request} (call : ShellConnEvent.X86_64.Boundary (eventRights r) b u a) :
    ∃ v, ShellConnEvent.X86_64.Run (eventRights r) b u v a ∧ Preserved u v ∧ v.mem = ShellConnEvent.X86_64.expected u a := by
  obtain ⟨v,run,_,_,live,sp,⟨a,b,c,d,e,f,_,fs,gs,_,mx,_⟩,mem⟩ := ShellConnEvent.X86_64.call call
  exact ⟨v,run,⟨⟨a,b,c,d,e,f,fs,gs,by rw [mx]⟩,returned run,sp,live⟩,mem⟩

variable {y : Cpu} {tr : List Observation} {res : Result} {post : Final} {d : Word}

def afterEvent (s : Cpu) (q : Request) (res : Result) (m : Mem) :=
  let recorded := appendRecord store (events s) (sentEvent q res.sent) m
  if res.error = 0 then recorded
  else ShellDrop.commit store (context s) (events s) (closedEvent q res.sent res.error) recorded

theorem notify (e : Boundary r τ b s q l) (linked : Linked r τ b s q l)
    (space : 64 ≤ q.room) (fit : res.sent ≤ used s)
    (pos : res.sent ≠ 0) (bound : res.error < 2^64)
    (path : Single r b y tr v) (lv : StateAt b s 194 v.mem v)
    (cv : cursor s (word res.sent) d (word res.error) v)
    (h : Good τ s q m v.mem) (head : Header s q l v.mem q.count)
    (done : Done τ s q post (afterEvent s q res m)) :
    notifyRun r b s q l res post y tr := by
  obtain ⟨u,run,st,p0,p1,mem⟩ := notifyStep e linked h.stable lv cv head.handle
  have safe : Stable (Workspace τ s) v.mem u.mem := by rw [mem];exact notifySafe _ _
  have hu := h.temp safe
  have updated := Header.temp e head (tempOnly safe)
  have call := notifyCall e linked hu.stable space fit st p0 p1 mem updated
  have ok := reserved e.valid space res.sent res.error
  obtain ⟨z,trace,⟨keep,pc,sp,live⟩,out⟩ := recordEvent call
  refine ⟨u,singleAppend path run,call,z,trace,?_⟩
  obtain ⟨_,_,held,stk,back,cur⟩ := st
  have atZ : StateAt b s 234 z.mem z :=
    ⟨pc.trans back,live,by rw [sp,stk,link,BitVec.sub_add_cancel],held.combine keep,rfl⟩
  change z.mem = appendRecord store (u.regs.rdi) (sentEvent q res.sent) u.mem at out
  rw [p0] at out
  have hz : Good τ s q (appendRecord store (events s) (sentEvent q res.sent) m) z.mem := by
    rw [out]
    exact Good.append e hu ok.1 ok.2.1 rfl
  obtain ⟨w,normal,lw,cw⟩ := normalStep e hz.stable atZ (cur.keep keep)
  dsimp only [afterEvent] at done
  by_cases fatal : res.error = 0
  · rw [if_pos fatal] at done ⊢
    rw [if_pos (show word res.error = 0#64 by rw [fatal])] at lw
    exact complete e normal lw.current (by rw [lw.2.2.2.2];exact hz) done
  · rw [if_neg fatal] at done ⊢
    have ne : word res.error ≠ 0#64 := by
      intro eq
      have x := congrArg BitVec.toNat eq
      simp [word] at x
      omega
    rw [if_neg ne] at lw
    obtain ⟨t,skip,lt,ct⟩ := skipStep e hz.stable lw cw
    refine release e linked space fit fatal (singleAppend normal skip) lt.current ct ?_ ?_ done
    · rw [lt.2.2.2.2];exact hz
    · rw [lt.2.2.2.2,out]
      simp only [closedEvent,if_neg pos]
      exact Header.append (a:=sentEvent q res.sent) e updated ok.1 ok.2.1 rfl

end Libp2p.ShellFlush.X86_64.MacOS
