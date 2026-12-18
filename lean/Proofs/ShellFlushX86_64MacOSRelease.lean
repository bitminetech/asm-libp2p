import Proofs.ShellDropX86_64MacOSEqual
import Proofs.ShellFlushX86_64MacOSEntries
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
variable {y : Cpu} {tr : List Observation} {res : Result} {post : Final} {x d err : Word}

def Done (τ : Word) (s : Cpu) (q : Request) (post : Final) (old : Mem) :=
  ∀ u, Preserved s u → u.regs.rax = 0 → Good τ s q old u.mem → post u

theorem complete (e : Boundary r τ b s q l) (path : Single r b y tr v)
    (st : StateAt b s 276 v.mem v) (h : Good τ s q m v.mem)
    (done : Done τ s q post m) : finishRun r b s post y tr := by
  obtain ⟨t,run,abi,status,mem⟩ := succeed e path st h.stable h.save
  exact ⟨t,run,done t abi status (by rw [mem];exact h)⟩

theorem releaseMemory (e : Boundary r τ b s q l) {a : Request} (valid : Valid a) (fits : Fits a)
    (extent : a.extent = q.extent) (h : Good τ s q m u.mem)
    (st : AtChild s (dropBase b) (b+276) x d err u)
    (p0 : u.regs.rdi = context s) (p1 : u.regs.rsi = events s)
    (finalMem : ShellDrop.X86_64.MacOS.FinalMemory u a v.mem) :
    Good τ s q (ShellDrop.commit store (context s) (events s) a m) v.mem := by
  have stk := st.2.2.2.1
  unfold ShellDrop.X86_64.MacOS.FinalMemory ShellDrop.X86_64.MacOS.result ShellDrop.X86_64.MacOS.entry ShellDrop.X86_64.MacOS.events at finalMem
  rw [p0,p1] at finalMem
  apply (Good.commit e h valid fits extent).temp
  intro p away
  apply finalMem p
  intro hit
  apply away
  apply below
  have addr : ShellDrop.X86_64.MacOS.link u = low s := by
    simp [ShellDrop.X86_64.MacOS.link,ShellDrop.X86_64.MacOS.frame,stk,low,link,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  unfold ShellDrop.X86_64.MacOS.body at hit
  rw [addr] at hit
  apply slice (k:=0) (n:=48) (by decide)
  simpa [word] using hit

theorem release (e : Boundary r τ b s q l) (linked : Linked r τ b s q l)
    (space : 64 ≤ q.room) (fit : res.sent ≤ used s) (fatal : res.error ≠ 0)
    (path : Single r b y tr v) (lv : StateAt b s 252 v.mem v)
    (cv : cursor s (word res.sent) d (word res.error) v)
    (h : Good τ s q m v.mem) (head : Header s q l v.mem (closedEvent q res.sent res.error).count)
    (done : Done τ s q post (ShellDrop.commit store (context s) (events s)
      (closedEvent q res.sent res.error) m)) :
    releaseRun r b s q l res post y tr := by
  obtain ⟨u,run,st,p0,p1,p2,mem⟩ := dropStep e linked h.stable lv cv
  have safe : Stable (Workspace τ s) v.mem u.mem := by rw [mem];exact dropSafe _
  have hu := h.temp safe
  have updated := Header.temp e head (tempOnly safe)
  have call := dropCall e linked hu.stable space fit st p0 p1 p2 mem updated
  have ok := (reserved e.valid space res.sent res.error).2.2
  obtain ⟨x,check,after⟩ := ShellDrop.X86_64.MacOS.assemble
    (fun _ s q t _ => ShellDrop.X86_64.MacOS.Preserved s t ∧ ShellDrop.X86_64.MacOS.Out s q t)
    (fun _ _ _ _ _ abi out _ _ => ⟨abi,out⟩) r  _ _ _ _ call
  rw [if_pos ok.2] at after
  obtain ⟨fd,none,z,pre,ready,rest⟩ := after
  refine ⟨u,singleAppend path run,call,by rw [released,if_neg fatal];exact fd,
    none,x,check,z,pre,ready,?_⟩
  intro w reply
  obtain ⟨t,trace,⟨keep,pc,sp,live⟩,_,eq⟩ := rest w reply
  have ht := releaseMemory (v:=t) e ok.1 ok.2 rfl hu st p0 p1 eq
  obtain ⟨_,_,held,stk,back,_⟩ := st
  have atT : StateAt b s 276 t.mem t :=
    ⟨pc.trans back,live,by rw [sp,stk,link,BitVec.sub_add_cancel],held.combine keep,rfl⟩
  exact ⟨t,trace,complete e singleNil atT ht done⟩

end Libp2p.ShellFlush.X86_64.MacOS
