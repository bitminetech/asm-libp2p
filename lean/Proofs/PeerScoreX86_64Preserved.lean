import Proofs.PeerScoreX86_64Headers
namespace Libp2p.PeerScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y v : Word}
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

open VarintLength.X86_64 (ambient)

structure Preserved (s t : Cpu) : Prop where
  env : ambient t = ambient s
  rbx : t.regs.rbx = s.regs.rbx
  rbp : t.regs.rbp = s.regs.rbp
  r12 : t.regs.r12 = s.regs.r12
  r13 : t.regs.r13 = s.regs.r13
  r14 : t.regs.r14 = s.regs.r14
  r15 : t.regs.r15 = s.regs.r15

theorem Preserved.context (pr : Preserved t u) (h : Context c t) : Context c u :=
  ⟨pr.r15.trans h.state,pr.rbx.trans h.peer,pr.r14.trans h.output⟩

theorem Preserved.cursor {i : Nat} (pr : Preserved t u) (h : Cursor c t i) : Cursor c u i :=
  ⟨pr.context h.toContext,pr.rbp.trans h.index,pr.r12.trans h.topic,pr.r13.trans h.limit⟩

theorem Preserved.resume (pr : Preserved t u) (e : Boundary rights c s) {ip : Word}
    (h : Via c s t ip) (pc : u.rip = x) (live : u.ms = none)
    (sp : u.regs.rsp = t.regs.rsp + 8) (k : Nat) (hi : k < 104) (al : k % 8 = 0)
    (v : Word) (mem : u.mem = poke t.mem (c.frame+word k) v) :
    At c s u x ∧ peek u.mem (c.frame+word k) = v := by
  have a := pr.env
  simp only [ambient,Prod.mk.injEq] at a
  obtain ⟨fs,gs,xm,csr,mm⟩ := a
  have keep : kept t u := by simp only [kept,retained,fs,gs,xm,csr,mm]
  refine ⟨⟨⟨live,?_,h.keep.trans keep,?_,?_,?_⟩,pc,?_⟩,?_⟩
  · rw [mem];exact Same.writeAt e h.frame (.inl (c.localAt k (by omega) al)) _
  · rw [mem];exact Slots.writeAt e h.saved hi al _
  · rw [csr];exact h.masked
  · rw [csr];exact h.rounding
  · rw [sp,h.stack,BitVec.sub_add_cancel]
  · rw [mem];exact localRead _ _ _

end Libp2p.PeerScore.X86_64
