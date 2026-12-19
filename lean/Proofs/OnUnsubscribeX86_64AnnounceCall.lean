import Proofs.GSAnnounceX86_64Equal
import Proofs.OnUnsubscribeX86_64Shield
import Proofs.OnUnsubscribeX86_64Sending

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

theorem announceCall (e : Boundary rights c s) (env : Environment rights c s)
    (h : Sending c s t i) (yes : active c.a.q i) :
    ∃ u es, AnnounceRun rights c i t u es ∧ AnnounceDone c s u i := by
  have ann := e.geometry.announce i yes
  have data : GSAnnounce.Header (byteView t.mem).read64 (c.frame+56) c.a.q.announce := by
    unfold GSAnnounce.Header
    rw [ann.start,ann.count,ann.topic,ann.subscribe]
    simp only [BitVec.add_assoc]
    exact ⟨h.rack.first,h.rack.total,h.rack.offset,h.rack.zero80,h.rack.zero88,h.rack.zero96⟩
  obtain ⟨entry,inside⟩ := env.announce i yes t h.frame h.live
    h.site h.prior ann.valid data
  obtain ⟨u,run,abi,_,post,foot⟩ := GSAnnounce.X86_64.verified entry
  have outside (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) :
      u.mem.read x = t.mem.read x :=
    foot x (fun hy => no (inside x hy))
  have unchanged : Beyond c (view t.mem) (view u.mem) := by
    intro x no
    exact outside x no
  have sub (x : Word) (no : ¬ c.owned x) : ¬(c.nested x ∨ c.a.writes x) :=
    fun hx => no (hx.imp_left nestedStack)
  have prior : published c s i (project c.a (view u.mem)) := by
    refine ⟨t,h.prior,h.site,data,?_⟩
    rw [post,view]
  have frame : Same c s u.mem := by
    exact fun x no => (outside x (sub x no)).trans (h.frame x no)
  have same : kept u = kept t := by
    obtain ⟨b,bp,g,h',i,j,fs,gs,xm,csr0,mm⟩ := abi.1
    simp only [kept,ScoreMeshLeave.X86_64.saved,b,bp,g,h',i,j,fs,gs,xm,csr0,mm]
  have stack : u.regs.rsp = c.frame := by
    rw [abi.2.2.1,h.site.stack];bv_omega
  have status := abi.2.2.2
  have pc := abi.2.1
  exact ⟨u,_,⟨entry,h.site,run,rfl⟩,
    ⟨⟨⟨status,frame,same.trans h.keep,h.saved.keep e unchanged⟩,pc.trans h.site.link,stack⟩,h.rack.keep e unchanged,prior⟩⟩

end Libp2p.OnUnsubscribe.X86_64
