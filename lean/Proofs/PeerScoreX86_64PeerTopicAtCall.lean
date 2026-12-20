import Proofs.PeerScoreX86_64Preserved
import Proofs.PeerScoreX86_64PeerTopicAtBoundary
import Proofs.PeerTopicAtX86_64Equal
namespace Libp2p.PeerScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y v : Word}
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def pairEvents (c : Call) : List Event :=
  (PeerTopicAt.X86_64.path.map (PeerTopicAt.X86_64.eventAt c.cell (c.frame+64) c.a.state
    (c.frame+80) (c.frame-8))).map Event.pair

theorem invokePeerTopicAt (e : Boundary rights c s) (lib : Linked rights c s)
    (h : Via c s t c.cell) {i : Nat} (hi : i < c.a.q.topicCount)
    (state : t.regs.rdi = c.a.state) (arg1 : t.regs.rsi = c.frame+64)
    (arg2 : t.regs.rdx = c.frame+80) (link : t.mem.readSize .q t.regs.rsp = c.base+222)
    (input : t.mem.readSize .q (c.frame+64) = word c.a.index) (topic : t.mem.readSize .q (c.frame+72) = word i) :
    ∃ u, Path rights c t (pairEvents c) u ∧ At c s u (c.base+222) ∧ Preserved t u ∧
      u.mem = poke t.mem (c.frame+80) (word (PeerTopicAt.slotOffset c.a.rows c.a.q.topicCount c.a.index i)) ∧
      peek u.mem (c.frame+80) = word (PeerTopicAt.slotOffset c.a.rows c.a.q.topicCount c.a.index i) := by
  obtain ⟨entry,eq⟩ := pairBoundary e lib h hi state arg1 arg2 link input topic
  obtain ⟨u,_,run,_,pc,sp,live,memory,regs,env,_⟩ := PeerTopicAt.X86_64.executes _ _ entry
  have changeMem := memory.trans eq
  have keep : Preserved t u := ⟨env,
    regs .rbx (by simp),regs .rbp (by simp),regs .r12 (by simp),
    regs .r13 (by simp),regs .r14 (by simp),regs .r15 (by simp)⟩
  obtain ⟨back,result⟩ := keep.resume e h (pc.trans link) live sp 80 (by decide) (by decide) _ changeMem
  refine ⟨u,?_,back,keep,changeMem,result⟩
  have path := Path.pair (rights:=rights) (c:=c) entry run
  rw [PeerTopicAt.X86_64.callTrace,arg1,arg2,h.stack,state] at path
  exact path

end Libp2p.PeerScore.X86_64
