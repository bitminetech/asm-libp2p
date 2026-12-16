import Proofs.MeshAddX86_64Memory
namespace Libp2p.MeshAdd.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




private theorem sendEq (d : Word) (g : GSSendGraft.Request)
    (p : t.regs.rdi = s.regs.rdi) (a : t.regs.rsi = s.regs.rsi)
    (m : t.mem = s.mem) (sp : t.regs.rsp = s.regs.rsp) :
    GSSendGraft.X86_64.result d t g = GSSendGraft.X86_64.result d s g := by
  simp only [GSSendGraft.reference,GSSendGraft.X86_64.result,GSSendGraft.X86_64.spills,
    GSSendGraft.X86_64.reserve,GSSendGraft.X86_64.publish,GSSendGraft.X86_64.frame,
    GSSendGraft.X86_64.slot,p,a,m,sp]

theorem invoke (e : Boundary r b s q) (h : AtPC s t (b-11104) (frame s) (save b s (joined s q)))
    (p : t.regs.rdi = s.regs.rdi) (a : t.regs.rsi = s.regs.rsi) :
    ∃ u, GSSendGraft.X86_64.Run r (b-11104) t u q.graft ∧
      GSSendGraft.X86_64.events (b-11104) t q.graft =
        GSSendGraft.X86_64.events (b-11104) (nested s) q.graft ∧
      AtPC s u (b+122) (frame s+8) (result b s q) ∧ u.regs.rax = 0 ∧
      Stable (owned s q) s.mem (result b s q) := by
  obtain ⟨ip,live,regs,sp,mem⟩ := h
  obtain ⟨u,run,⟨saved,pc,stk,ok⟩,zero,mods,foot⟩ :=
    GSSendGraft.X86_64.verified (e.graft _ ip live sp p a mem)
  have code := GSSendGraft.X86_64.traceEq (s:=t) (t:=nested s) (b-11104) q.graft p a sp
  have out : u.mem = result b s q := by
    rw [mods]
    let v := {nested s with mem := save b s (joined s q)}
    change _ = GSSendGraft.X86_64.result (b-11104) v q.graft
    exact sendEq _ _ p a mem sp
  have inside : GSSendGraft.X86_64.footprint t q.graft = edits s q := by
    funext x
    simp only [edits,GSSendGraft.X86_64.footprint,GSSendGraft.X86_64.owned,
      GSSendGraft.X86_64.localBytes,GSSendGraft.X86_64.innerBytes,GSSendGraft.X86_64.frame,
      GSSendGraft.X86_64.requestBytes,GSSendGraft.X86_64.stateBytes,p,a,sp]
    rfl
  unfold GSSendGraft.X86_64.Footprint at foot
  rw [inside,mem,out] at foot
  rw [GSSendGraft.X86_64.ret,mem,sp,save,write,readStored] at pc
  rw [sp] at stk
  refine ⟨u,run,code,⟨pc,ok,?_,stk,out⟩,zero,thenWrite (savedJoin e) (widen
    (show Stable (edits s q) _ _ from foot) (fun _ => Or.inr))⟩
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := saved
  exact ⟨h0.trans k0,h1.trans k1,h2.trans k2,h3.trans k3,h4.trans k4,h5.trans k5,h6.trans k6,h7.trans k7,h8.trans k8,h9.trans k9,h10.trans k10⟩

end Libp2p.MeshAdd.X86_64
