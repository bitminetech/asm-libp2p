import Proofs.PeerScoreX86_64Preserved
import Proofs.PeerScoreX86_64PeerIdxBoundary
import Proofs.PeerIdxX86_64Equal
namespace Libp2p.PeerScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y v : Word}
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def indexEvents (c : Call) : List Event :=
  (PeerIdx.X86_64.path.map (PeerIdx.X86_64.eventAt c.peerIndex (c.frame+48) (c.a.state+1328)
    (c.frame+56) (c.frame-8))).map Event.index

theorem invokePeerIdx (e : Boundary rights c s) (lib : Linked rights c s)
    (h : Via c s t c.peerIndex)
    (state : t.regs.rdi = c.a.state) (arg1 : t.regs.rsi = c.frame+48)
    (arg2 : t.regs.rdx = c.frame+56) (link : t.mem.readSize .q t.regs.rsp = c.base+83)
    (input : t.mem.readSize .q (c.frame+48) = word (PeerAt.slotOffset c.a.peers c.a.index)) :
    ∃ u, Path rights c t (indexEvents c) u ∧ At c s u (c.base+83) ∧ Preserved t u ∧
      u.mem = poke t.mem (c.frame+56) (word c.a.index) ∧
      peek u.mem (c.frame+56) = word c.a.index := by
  obtain ⟨entry,eq⟩ := indexBoundary e lib h state arg1 arg2 link input
  obtain ⟨u,_,run,_,pc,sp,live,memory,regs,env,_⟩ := PeerIdx.X86_64.executes _ _ entry
  have changeMem := memory.trans eq
  have keep : Preserved t u := ⟨env,
    regs .rbx (by simp),regs .rbp (by simp),regs .r12 (by simp),
    regs .r13 (by simp),regs .r14 (by simp),regs .r15 (by simp)⟩
  obtain ⟨back,result⟩ := keep.resume e h (pc.trans link) live sp 56 (by decide) (by decide) _ changeMem
  refine ⟨u,?_,back,keep,changeMem,result⟩
  have path := Path.index (rights:=rights) (c:=c) entry run
  rw [PeerIdx.X86_64.callTrace,arg1,arg2,h.stack,PeerIdx.X86_64.tableField,state] at path
  exact path

end Libp2p.PeerScore.X86_64
