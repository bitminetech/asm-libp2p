import Proofs.PeerScoreX86_64Preserved
import Proofs.PeerScoreX86_64IpCountBoundary
import Proofs.IpCountX86_64Equal
namespace Libp2p.PeerScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y v : Word}
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def ipEvents (c : Call) : List Event :=
  (IpCount.X86_64.publicTrace c.count c.a.state (c.a.peer+96) (c.frame+40)
    (c.frame-8) c.a.q.address c.a.peers c.a.q.entries).map Event.ip

private theorem returned {r : IpCount.X86_64.Rights} {base stop : Word} {xs}
    (run : IpCount.X86_64.FirstReturn r base stop t xs u) : u.rip = stop := by
  induction run with
  | done _ pc => exact pc
  | next _ _ _ _ _ _ _ ih => exact ih

theorem invokeIpCount (e : Boundary rights c s) (lib : Linked rights c s) (h : Via c s t c.count)
    (state : t.regs.rdi = c.a.state) (query : t.regs.rsi = c.a.peer+96)
    (out : t.regs.rdx = c.frame+40) (link : t.mem.readSize .q t.regs.rsp = c.base+631) :
    ∃ u, Path rights c t (ipEvents c) u ∧ At c s u (c.base+631) ∧ Preserved t u ∧
      u.mem = poke t.mem (c.frame+40) (count c.a.q) ∧
      peek u.mem (c.frame+40) = count c.a.q := by
  obtain ⟨entry,key⟩ := ipBoundary e lib h state query out link
  obtain ⟨u,run,_,_,live,sp,pr,changeMem⟩ := IpCount.X86_64.call entry
  have pc := returned run
  rw [key,out] at changeMem
  obtain ⟨bx,bp,r12,r13,r14,r15,_,_,fs,gs,xm,csr,mm⟩ := pr
  have keep : Preserved t u :=
    ⟨by simp [VarintLength.X86_64.ambient,fs,gs,xm,csr,mm],bx,bp,r12,r13,r14,r15⟩
  obtain ⟨back,result⟩ := keep.resume e h (pc.trans link) live sp 40 (by decide) (by decide) _ changeMem
  refine ⟨u,?_,back,keep,changeMem,result⟩
  have path := Path.ip (rights:=rights) (c:=c) entry run
  rw [IpCount.X86_64.events,key,out,state,query,h.stack] at path
  exact path

end Libp2p.PeerScore.X86_64
