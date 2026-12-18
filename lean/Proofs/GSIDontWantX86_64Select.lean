import Proofs.GSIDontWantX86_64ReadSender
import Proofs.GSIDontWantX86_64ReadTag
import Proofs.GSIDontWantX86_64ReadFlags
import Proofs.GSIDontWantX86_64ReadStream
import Proofs.GSIDontWantX86_64ReadMember
import Proofs.GSIDontWantX86_64ReadPartial
import Proofs.GSIDontWantX86_64ReadTest
namespace Libp2p.GSIDontWant.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


variable {cur cell count : Word} {x : Entry} {n : Nat}
theorem prepend {ks : List Block} {k : Block} {P : Cpu → Prop}
    (h : Piece r b s t u k) (g : ∃ w, Chain r b s u w ks ∧ P w) :
    ∃ w, Chain r b s t w (k::ks) ∧ P w := by
  obtain ⟨w,tail,res⟩ := g
  exact ⟨w,⟨u,h,tail⟩,res⟩

theorem selectPeer (e : Boundary r b s q) (d : Live s t (b+65)) (mem : t.mem = m)
     (st : Stable (Rest s q) (saved s) m) (p : ptr t = ptr s) (src : arg t = arg s) (num : t.regs.rdx = count) (ix : t.regs.rcx = cur) (loc : t.regs.r8 = cell) (h : RowAt r b s q cur cell x n m) :
    ∃ u, Chain r b s t u (gates q cur cell x) ∧
      Live s u (if eligible q cur x then b+142 else b+194) ∧ u.mem = m ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.regs.rdx = count ∧ u.regs.rcx = cur ∧ u.regs.r8 = cell := by
  unfold gates eligible
  obtain ⟨u,run,d,mem,p,src,num,ix,loc⟩ := readSender e d mem st p src num ix loc
  by_cases h0 : cur = q.sender
  case pos =>
    simp only [ne_eq,show (cur = q.sender) = True from propext (iff_true_intro h0),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
    exact ⟨u,⟨u,run,rfl⟩,d,mem,p,src,num,ix,loc⟩
  simp only [ne_eq,show (cur = q.sender) = False from propext (iff_false_intro h0),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
  refine prepend run ?_
  obtain ⟨u,run,d,mem,p,src,num,ix,loc,addr⟩ := readTag e d mem st p src num ix loc h
  by_cases h1 : tag x = 1
  case neg =>
    simp only [ne_eq,show (tag x = 1) = False from propext (iff_false_intro h1),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
    exact ⟨u,⟨u,run,rfl⟩,d,mem,p,src,num,ix,loc⟩
  simp only [ne_eq,show (tag x = 1) = True from propext (iff_true_intro h1),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
  refine prepend run ?_
  obtain ⟨u,run,d,mem,p,src,num,ix,loc,addr,fl⟩ := readFlags e d mem st p src num ix loc h addr
  by_cases h2 : caps x = 10
  case neg =>
    simp only [ne_eq,show (caps x = 10) = False from propext (iff_false_intro h2),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
    exact ⟨u,⟨u,run,rfl⟩,d,mem,p,src,num,ix,loc⟩
  simp only [ne_eq,show (caps x = 10) = True from propext (iff_true_intro h2),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
  refine prepend run ?_
  obtain ⟨u,run,d,mem,p,src,num,ix,loc,fl⟩ := readStream e d mem st p src num ix loc h addr fl
  by_cases h3 : x.packet.push.outbound = -1
  case pos =>
    simp only [ne_eq,show (x.packet.push.outbound = -1) = True from propext (iff_true_intro h3),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
    exact ⟨u,⟨u,run,rfl⟩,d,mem,p,src,num,ix,loc⟩
  simp only [ne_eq,show (x.packet.push.outbound = -1) = False from propext (iff_false_intro h3),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
  refine prepend run ?_
  obtain ⟨u,run,d,mem,p,src,num,ix,loc,fl,subscribed⟩ := readMember e d mem st p src num ix loc h fl
  by_cases h4 : GSIDontWant.sub x = 3
  case neg =>
    simp only [ne_eq,show (GSIDontWant.sub x = 3) = False from propext (iff_false_intro h4),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
    exact ⟨u,⟨u,run,rfl⟩,d,mem,p,src,num,ix,loc⟩
  simp only [ne_eq,show (GSIDontWant.sub x = 3) = True from propext (iff_true_intro h4),if_true,if_false,not_true_eq_false,not_false_eq_true,true_and,false_and] at d ⊢
  refine prepend run ?_
  obtain ⟨u,run,d,mem,p,src,num,ix,loc⟩ := readPartial e d mem st p src num ix loc fl subscribed
  exact ⟨u,⟨u,run,rfl⟩,d,mem,p,src,num,ix,loc⟩

end Libp2p.GSIDontWant.X86_64
