import Proofs.CtlPruneX86_64Leave
import Proofs.ConnTeardownX86_64Invoke1
import Proofs.PeerDownX86_64Equal
import Models.ConnTeardownX86_64Depart
import Proofs.ConnTeardownTrail

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {before : States c.a}


private theorem rowControl (rows : List GossipPeerDown.Row) (m : BitVec 32) :
    rows.foldl GossipPeerDown.X86_64.rowFlags m &&& 0xffc0#32 = m &&& 0xffc0#32 := by
  induction rows generalizing m with
  | nil => rfl
  | cons row rows ih =>
    rw [List.foldl_cons,ih]
    unfold GossipPeerDown.X86_64.rowFlags
    split
    · split
      · exact CtlPrune.X86_64.scoringControl _ _
      · rfl
    · rfl

theorem invokeDown (e : Boundary rights c s) (env : DepartEnvironment rights c s before)
    (h : Held c s t) (site : DepartSite c t) (prev : before (project c.a (view t.mem)))
    (data : PeerDown.Inputs (c.a.departure (c.frame+64)) (view t.mem).read64) :
    ∃ u, DepartRun rights c t u ∧ At c s u (c.base+810) ∧
      downState c c.a.q.down before (project c.a (view u.mem)) := by
  obtain ⟨entry,inside⟩ := env.entry t h.frame h.live site prev data
  obtain ⟨xs,plan,d,u,run,value,abi,foot,nested,bnd,_⟩ := PeerDown.X86_64.verified entry
  have outside (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) :
      u.mem.read x = t.mem.read x :=
    foot x (fun hy => no (inside x hy))
  have unchanged : Beyond c (view t.mem) (view u.mem) := by
    intro x no
    exact outside x no
  have sub (x : Word) (no : ¬ c.owned x) : ¬(c.nested x ∨ c.a.writes x) :=
    fun hx => no (hx.imp_left nestedStack)
  have frame : Same c s u.mem := by
    exact fun x no => (outside x (sub x no)).trans (h.frame x no)
  obtain ⟨pc,sp,status,save⟩ := abi
  have ctrl : u.mxcsr &&& 0xffc0#32 = t.mxcsr &&& 0xffc0#32 := by
    rw [value.2.2.2.2.2.2.2.2.2,value.2.2.2.1.2.2.2.1,value.2.2.1.2.2,rowControl,value.2.1]
  have same : kept u = kept t := Prod.ext save ctrl
  have stack : u.regs.rsp = c.frame := by rw [sp,site.stack]; bv_omega
  exact ⟨u,⟨entry,site,xs,plan,d,run,nested,bnd⟩,⟨⟨status,frame,same.trans h.keep,h.saved.keep e unchanged⟩,pc.trans site.link,stack⟩,t,d,u,prev,site,data,value,rfl⟩

end Libp2p.ConnTeardown.X86_64
