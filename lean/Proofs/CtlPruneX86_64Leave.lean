import Proofs.CtlPruneX86_64Removal
import Models.CtlPruneX86_64Leave

namespace Libp2p.CtlPrune.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {pos i : Nat}

theorem removeCall (e : Boundary rights c s) (h : Removing c s t pos i)
    (found : CtlPrune.target c.a.q = some i) (active : joined (c.a.q.row i)) :
    ∃ u es, LeaveRun rights c i t u es ∧ Waiting c s u pos i := by
  have hi := targetBound _ found
  have data := h.fresh.records i hi
  rw [← show read t.mem = (view t.mem).read64 from funext (readView _)] at data
  have entry := e.removeEnvironment i found t h.frame h.pc h.live h.stack h.link
    h.cell h.topic h.clock h.scoring ⟨active,e.geometry.consistent i hi active⟩ data
  obtain ⟨u,run,abi,_,post,_,foot⟩ := MeshRemove.X86_64.verified entry
  have outside (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) :
      u.mem.read x = t.mem.read x :=
    foot x (fun hy => no (removeBytes h found active hy))
  have saved : Slots c s (view u.mem) pos (fields c.a.q) (c.a.cell i) := by
    apply h.saved.keep
    intro x k y hy
    have eq := outside y (shield e k hy)
    exact eq
  have sub (x : Word) (no : ¬ c.owned x) : ¬(c.nested x ∨ c.a.writes x) :=
    fun hx => no (hx.imp_left nestedStack)
  have staged := afterRemoval e h found active post
  have frame : Same c s u.mem := by
    exact fun x no => (outside x (sub x no)).trans (h.frame x no)
  obtain ⟨pc,sp,status,reg⟩ := abi
  have stack : u.regs.rsp = c.frame := by rw [sp,h.stack];bv_omega
  exact ⟨u,_,⟨entry,run,rfl,h.stack,h.link,h.cell,h.topic,h.clock,h.scoring⟩,
    ⟨⟨⟨status,frame,reg.trans h.keep,saved⟩,pc.trans h.link,stack⟩,staged⟩⟩

end Libp2p.CtlPrune.X86_64
