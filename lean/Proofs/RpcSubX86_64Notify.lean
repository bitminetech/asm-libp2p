import Proofs.RpcSubX86_64Compare
import Models.RpcSubX86_64Notify
import Proofs.RpcSubX86_64Byte
import Proofs.PeerTopicX86_64Equal
import Proofs.RpcSubNotification

namespace Libp2p.RpcSub.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem notifyCall (e : Boundary rights c s) (env : NotifyEnvironment rights c s)
    (h : Held c s t) (site : NotifySite c t) (valid : PeerTopic.Valid (notification c.a.q f))
    (data : PeerTopic.Inputs (view t.mem).read64 c.a.actions (c.frame+176) (c.frame+48) (notification c.a.q f))
    (bytes : ∀ j < (notification c.a.q f).n, (view t.mem).read8 (c.frame+208+word j) =
      (notification c.a.q f).payload j) :
    ∃ u, NotifyRun rights c f t u ∧ At c s u (c.base+779) ∧
      u.regs.rax = PeerTopic.status (notification c.a.q f) ∧
      (view u.mem) = PeerTopic.reference Arm64.Memory.write8 Arm64.Memory.write64 c.a.actions (notification c.a.q f) (view t.mem) := by
  have entry := env f valid t h.frame h.live site data bytes
  obtain ⟨u,run,abi,status,raw,_⟩ := PeerTopic.X86_64.verified entry
  have changed : (Same c s) (PeerTopic.reference Mem.write PeerTopic.X86_64.write c.a.actions (notification c.a.q f) t.mem) := by
    refine eventFrame _ _ _ valid ?_ ?_ _ h.frame
    · intro m hm x hx b y hy
      have ne : y ≠ x := fun eq => hy (.inr (.inr (eq.symm ▸ hx)))
      simpa [Mem.write,Mem.read,ne,List.find?,Ne.symm ne] using hm y hy
    · exact fun _ hm _ hx w => Same.writeAt e hm (.inr (fun y hy => .inr (hx y hy))) w
  unfold PeerTopic.X86_64.result at raw

  rw [site.state] at raw
  have frame : Same c s u.mem := by rw [raw];exact changed
  have memory : (view u.mem) = PeerTopic.reference Arm64.Memory.write8 Arm64.Memory.write64 c.a.actions (notification c.a.q f) (view t.mem) := by
    rw [raw]

    apply eventView _ _ _ _ writeView
    intro m x b
    apply congrArg Arm64.Memory.mk
    funext y
    by_cases eq : y = x <;> simp [view,byteView,Arm64.Memory.ofFn,Arm64.Memory.rawPerm,Arm64.Memory.write8,
      Mem.write,Mem.read,eq,List.find?,Ne.symm]
  have beyond : Beyond c (view t.mem) (view u.mem) := by
    rw [memory]
    exact fun x away => eventOutside valid c.a.actions _ x (fun k => away (.inr (.inr k)))
  have saved := Slots.keep e h.saved beyond
  obtain ⟨regs,pc,sp0,live⟩ := abi
  have same : kept u = kept t := by
    obtain ⟨a,b,d,g,j,k,fs,gs,xm,mx,mm⟩ := regs
    simp only [kept,ScoreMeshLeave.X86_64.saved,a,b,d,g,j,k,fs,gs,xm,mx,mm]
  have sp : u.regs.rsp = c.frame := by rw [sp0,site.stack];bv_omega

  exact ⟨u,⟨entry,site,run⟩,⟨⟨live,frame,same.trans h.keep,saved⟩,pc.trans site.link,sp⟩,status,memory⟩

end Libp2p.RpcSub.X86_64
