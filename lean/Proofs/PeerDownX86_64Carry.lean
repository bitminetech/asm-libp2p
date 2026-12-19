import Proofs.PeerDownX86_64Descriptor
namespace Libp2p.PeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable)
open MeshRemove.X86_64 (thenWrite widen unchanged)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000


theorem actualCopy (e : Boundary rights c s) (entry : Copy.X86_64.Entry (c.base-94480) t 48 48)
    (job : Copy.X86_64.readJob t = jobWords c.a) (src : t.regs.rsi = c.a.source)
    (dst : t.regs.rdx = c.a.target) :
    ∃ u, Copy.X86_64.Serial (c.base-94480) t u ∧ Copy.X86_64.ABI t u ∧
      u.regs.rax = 0 ∧ Copy.X86_64.extraState u = Copy.X86_64.extraState t ∧
      CopyView c.a t.mem.read u.mem.read := by
  obtain ⟨u,_,run,_,abi,⟨status,shadow⟩,_,_⟩ := Copy.X86_64.executeForPeerDown entry
  have seen := Copy.X86_64.extraObserved run
  unfold Copy.X86_64.expected at status shadow
  rw [job,decodeJob e.geometry,src,dst,jobResult e.geometry] at status
  refine ⟨u,run,abi,status,seen,?_⟩
  apply copyView (m:=Copy.X86_64.byteView t.mem) e.geometry (fun _ _ => rfl)
  intro x
  have view := shadow x.toNat x.isLt
  rw [job,decodeJob e.geometry,src,dst] at view
  simpa only [Copy.X86_64.byteView,BitVec.ofNat_toNat] using view

theorem copyFrame (e : Boundary rights c s) (room : ShellEvent.Fits c.a.q.action)
    (h : CopyView c.a t.mem.read u.mem.read) : Stable c.a.actionBytes t.mem u.mem := by
  intro x hx
  rw [h,if_neg]
  intro inside
  apply hx
  apply e.geometry.destination room
  apply withinCover
  have := e.geometry.idFits
  unfold Copy.Within at *
  omega

end Libp2p.PeerDown.X86_64
