import Proofs.CtlPruneX86_64Leave
import Proofs.MeshRemoveX86_64Equal
import Proofs.OnUnsubscribeX86_64Shield
import Proofs.OnUnsubscribeX86_64Removing

namespace Libp2p.OnUnsubscribe.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {i j : Nat}

theorem removeCall (e : Boundary rights c s) (env : Environment rights c s)
    (h : Removing c s t i j) (yes : active c.a.q i)
    (fit : j < c.a.q.peers) (member : joined (c.a.q.row j)) :
    ∃ u es, LeaveRun rights c i j t u es ∧ RemoveDone c s u i j := by
  have row := e.geometry.rows i yes j fit member
  have data : MeshRemove.Inputs (byteView t.mem).read64 (c.a.cell i j) (c.a.topic i) (c.frame+96) (c.a.state+920) (c.a.q.row j).leave :=
    env.leaveFields i yes j fit member _ h.prior h.rack.time
  obtain ⟨entry,inside⟩ := env.remove i yes j fit member t h.frame h.live (congrArg Prod.snd h.keep)
    h.site h.prior ⟨member,row.mesh⟩ data
  obtain ⟨u,run,abi,_,post,flags,foot⟩ := MeshRemove.X86_64.verified entry
  have outside (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) :
      u.mem.read x = t.mem.read x :=
    foot x (fun hy => no (inside x hy))
  have unchanged : Beyond c (view t.mem) (view u.mem) := by
    intro x no
    exact outside x no
  have sub (x : Word) (no : ¬ c.owned x) : ¬(c.nested x ∨ c.a.writes x) :=
    fun hx => no (hx.imp_left nestedStack)
  have prior : beforeRow c s i (j+1) (project c.a (view u.mem)) := by
    rw [nextRow,if_pos member]
    refine ⟨t,h.prior,h.site,data,?_⟩
    rw [post,view]
  have frame : Same c s u.mem := by
    exact fun x no => (outside x (sub x no)).trans (h.frame x no)
  obtain ⟨pc,sp,status,reg⟩ := abi
  have stack : u.regs.rsp = c.frame := by rw [sp,h.site.stack];bv_omega
  have same : kept u = kept t := by
    refine Prod.ext reg ?_
    change u.mxcsr &&& 0xffc0#32 = t.mxcsr &&& 0xffc0#32
    rw [show u.mxcsr = _ from flags]
    exact CtlPrune.X86_64.scoringControl _ _
  exact ⟨u,_,⟨entry,h.site,run,rfl⟩,
    ⟨⟨⟨status,frame,same.trans h.keep,h.saved.keep e unchanged⟩,pc.trans h.site.link,stack⟩,h.rack.keep e unchanged,prior⟩⟩

end Libp2p.OnUnsubscribe.X86_64
