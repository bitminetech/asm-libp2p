import Proofs.ShellDropARM64MacOSEqual
import Proofs.ShellFlushARM64MacOSEntries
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
variable {y : State} {tr : List Observation} {res : Result} {post : Final} {x d err : Word}

def Done (τ : Word) (s : State) (q : Request) (post : Final) (old : Memory) :=
  ∀ u, Preserved s u → u.readReg64 .x0 = 0 → Good τ s q old u.mem → post u

theorem complete (e : Boundary τ b s q l) (path : Single b y tr v)
    (st : StateAt b s 264 v.mem v) (h : Good τ s q m v.mem)
    (done : Done τ s q post m) : finishRun b s post y tr := by
  obtain ⟨t,run,abi,status,mem⟩ := succeed e path st h.stable h.save
  exact ⟨t,run,done t abi status (by rw [mem];exact h)⟩

theorem releaseMemory (e : Boundary τ b s q l) {a : Request} (valid : Valid a) (fits : Fits a)
    (extent : a.extent = q.extent) (h : Good τ s q m u.mem)
    (st : AtChild s (dropBase b) (b+264) x d err u)
    (p0 : u.readReg64 .x0 = context s) (p1 : u.readReg64 .x1 = events s)
    (finalMem : ShellDrop.ARM64.MacOS.FinalMemory u a v.mem) :
    Good τ s q (ShellDrop.commit store (context s) (events s) a m) v.mem := by
  have stk := st.2.2.2.1
  unfold ShellDrop.ARM64.MacOS.FinalMemory ShellDrop.ARM64.MacOS.result ShellDrop.ARM64.MacOS.entry ShellDrop.ARM64.MacOS.events at finalMem
  rw [p0,p1] at finalMem
  have scratch : Stable (Workspace τ s) u.mem (ShellDrop.ARM64.MacOS.saved u) := by
    have addr : ShellDrop.ARM64.MacOS.frame u = low s := by rw [ShellDrop.ARM64.MacOS.frame,stk];rfl
    unfold ShellDrop.ARM64.MacOS.saved
    rw [addr]
    refine ((reflStable _ _).word (p:=low s) (v:=u.readReg64 .x29) ?_).word ?_
    · intro x hit
      apply below
      apply slice (k:=0) (n:=8) (by decide)
      simpa [word] using hit
    · exact fun _ hit => below s _ (slice (k:=8) (by decide) hit)
  rw [finalMem]
  exact Good.commit e (h.temp scratch) valid fits extent

theorem release (e : Boundary τ b s q l) (linked : Linked τ b s q l)
    (space : 64 ≤ q.room) (fit : res.sent ≤ used s) (fatal : res.error ≠ 0)
    (path : Single b y tr v) (lv : StateAt b s 240 v.mem v)
    (cv : cursor s (word res.sent) d (word res.error) v)
    (h : Good τ s q m v.mem) (head : Header s q l v.mem (closedEvent q res.sent res.error).count)
    (done : Done τ s q post (ShellDrop.commit store (context s) (events s)
      (closedEvent q res.sent res.error) m)) :
    releaseRun b s q l res post y tr := by
  obtain ⟨u,run,st,p0,p1,p2,mem⟩ := dropStep e linked h.stable lv cv
  have safe : Stable (Workspace τ s) v.mem u.mem := by rw [mem];exact dropSafe _
  have hu := h.temp safe
  have updated := Header.temp e head (tempOnly safe)
  have call := dropCall e linked hu.stable space fit st p0 p1 p2 mem updated
  have ok := (reserved e.valid space res.sent res.error).2.2
  obtain ⟨x,check,after⟩ := ShellDrop.ARM64.MacOS.assemble
    (fun _ s q t _ => ShellDrop.ARM64.MacOS.Preserved s t ∧ ShellDrop.ARM64.MacOS.Out s q t)
    (fun _ _ _ _ _ abi out _ _ => ⟨abi,out⟩)  _ _ _ _ call
  rw [if_pos ok.2] at after
  obtain ⟨fd,none,z,pre,ready,rest⟩ := after
  refine ⟨u,singleAppend path run,call,by rw [released,if_neg fatal];exact fd,
    none,x,check,z,pre,ready,?_⟩
  intro w reply
  obtain ⟨t,trace,⟨keep,pc,sp,live⟩,_,eq⟩ := rest w reply
  have ht := releaseMemory (v:=t) e ok.1 ok.2 rfl hu st p0 p1 eq
  obtain ⟨_,_,held,stk,back,_⟩ := st
  have atT : StateAt b s 264 t.mem t :=
    ⟨pc.trans back,live,sp.trans stk,held.combine keep,rfl⟩
  exact ⟨t,trace,complete e singleNil atT ht done⟩

end Libp2p.ShellFlush.ARM64.MacOS
