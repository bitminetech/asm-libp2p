import Proofs.ShellConnEventARM64Equal
import Proofs.ShellFlushARM64MacOSRelease
namespace Libp2p.ShellFlush.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {τ : Word} {q : ShellConnEvent.Request} {l : ShellDrop.Lease}


open ShellConnEvent

theorem recordEvent {a : Request} (call : ShellConnEvent.ARM64.CallBoundary b u a) :
    ∃ v, ShellConnEvent.ARM64.Run b u v a ∧ Preserved u v ∧ v.mem = ShellConnEvent.ARM64.expected u a := by
  have result := ShellConnEvent.ARM64.call_execution call
  have keep := ShellConnEvent.ARM64.abi_roll u (ShellConnEvent.ARM64.callSites a)
  refine ⟨_,?_,⟨⟨?_,?_,?_⟩,result.2.1,?_,?_⟩,result.2.2.2.1⟩
  · rw [ShellConnEvent.ARM64.Run,← result.2.2.2.2]
    exact result.1.observed
  · intro j lo hi
    apply keep.2
    simp only [List.mem_cons,List.not_mem_nil]
    intro hit
    rcases hit with h|h|h|h|h|h|h|h <;> first | contradiction | (subst j;revert lo;decide)
  · intro j _ _
    have eq := congrArg (fun s : State => (s.readVReg128 j).setWidth 64) keep.1
    exact eq
  · have eq := congrArg (fun s : State => s.tpidrEl0) keep.1
    exact eq
  · have eq := congrArg (fun s : State => s.sp) keep.1
    exact eq
  · exact (congrArg (fun s : State => s.status) keep.1).trans call.running

variable {y : State} {tr : List Observation} {res : Result} {post : Final} {d : Word}

def afterEvent (s : State) (q : Request) (res : Result) (m : Memory) :=
  let recorded := appendRecord store (events s) (sentEvent q res.sent) m
  if res.error = 0 then recorded
  else ShellDrop.commit store (context s) (events s) (closedEvent q res.sent res.error) recorded

theorem notify (e : Boundary τ b s q l) (linked : Linked τ b s q l)
    (space : 64 ≤ q.room) (fit : res.sent ≤ used s)
    (pos : res.sent ≠ 0) (bound : res.error < 2^64)
    (path : Single b y tr v) (lv : StateAt b s 192 v.mem v)
    (cv : cursor s (word res.sent) d (word res.error) v)
    (h : Good τ s q m v.mem) (head : Header s q l v.mem q.count)
    (done : Done τ s q post (afterEvent s q res m)) :
    notifyRun b s q l res post y tr := by
  obtain ⟨u,run,st,p0,p1,mem⟩ := notifyStep e linked h.stable lv cv head.handle
  have safe : Stable (Workspace τ s) v.mem u.mem := by rw [mem];exact notifySafe _ _
  have hu := h.temp safe
  have updated := Header.temp e head (tempOnly safe)
  have call := notifyCall e linked hu.stable space fit st p0 p1 mem updated
  have ok := reserved e.valid space res.sent res.error
  obtain ⟨z,trace,⟨keep,pc,sp,live⟩,out⟩ := recordEvent call
  refine ⟨u,singleAppend path run,call,z,trace,?_⟩
  obtain ⟨_,_,held,stk,back,cur⟩ := st
  have atZ : StateAt b s 224 z.mem z :=
    ⟨pc.trans back,live,sp.trans stk,held.combine keep,rfl⟩
  change z.mem = appendRecord store (u.readReg64 .x0) (sentEvent q res.sent) u.mem at out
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

end Libp2p.ShellFlush.ARM64.MacOS
