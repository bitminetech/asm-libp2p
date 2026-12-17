import Proofs.ShellAcceptOneX86_64WindowsEntry
import Requirements.ShellAcceptOneX86_64WindowsEqual
namespace Libp2p.ShellAcceptOne.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem} {fd : Word} {err : Code} {snapshot : Mem}

theorem execute {xs : List (Fin 25)} {es : List Observation} {post : Cpu → Prop}
    (e : Boundary r b s) (h : Located b v xs ∧ trace v xs = es ∧
      (∀ x ∈ es, permits r x) ∧ post (roll v xs)) :
    ∃ u, Single r b v es u ∧ post u := by
  obtain ⟨l,tr,ok,o⟩ := h
  subst es
  have g := l.run e.code ok
  exact ⟨_,⟨g,fun _ other => segment_unique other g rfl⟩,o⟩


structure Waiting (snapshot : Mem) (s : Cpu) (u : Cpu) (dest back : Word) : Prop where
  pc : u.rip = dest
  live : u.ms = none
  keep : Kept s u
  stack : u.regs.rsp = outerLink s
  saved : Saved snapshot s u.mem
  resume : ret u = back

structure Resumed (snapshot : Mem) (s : Cpu) (v : Cpu) (dest : Word) : Prop where
  pc : v.rip = dest
  live : v.ms = none
  keep : Kept s v
  stack : v.regs.rsp = frame s
  saved : Saved snapshot s v.mem

variable {dest back : Word}

theorem combine (x : Kept s u) (y : Kept u v) : Kept s v := by
  obtain ⟨a,b,c,d,f,g,h,i,j⟩ := x
  obtain ⟨a',b',c',d',f',g',h',i',j'⟩ := y
  exact ⟨a'.trans a,b'.trans b,c'.trans c,d'.trans d,f'.trans f,g'.trans g,h'.trans h,i'.trans i,j'.trans j⟩

theorem Waiting.native (e : Boundary r b s) (h : Waiting snapshot s u dest back)
    (exec : r.execute dest 6) : Native r dest back u := by
  refine ⟨h.pc,h.live,h.resume,?_,by rw [h.pc];exact exec,by rw [h.stack];exact e.push.1,?_,?_⟩
  · rw [h.stack];exact e.setup.alignedStack
  · have he := e.stackExtent
    have hl := s.regs.rsp.isLt
    rw [h.stack,outerLink,frame,BitVec.sub_sub,BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def]
      change 48 ≤ _
      omega)]
    change s.regs.rsp.toNat - 48 + 40 ≤ 2^64
    omega
  · rw [h.stack,geometry];exact e.home

theorem Waiting.changes (h : Waiting snapshot s u dest back) (reply : Reply u v) : Stable (work s) u.mem v.mem := by
  intro x hx
  apply reply.changes
  rw [h.stack,geometry]
  exact fun g => hx (.inr (.inr g))

theorem Waiting.resumeAt (e : Boundary r b s) (h : Waiting snapshot s u dest back) (reply : Reply u v) :
    Resumed snapshot s v back :=
  ⟨reply.resume.trans h.resume,reply.live,combine h.keep reply.keep,
    by rw [reply.stack,h.stack,geometry],h.saved.work e (h.changes reply)⟩

theorem acceptReply (e : Boundary r b s) (h : Waiting s.mem s u (openPC b) (openRet b))
    (reply : AcceptReply s u v) : Resumed v.mem s v (openRet b) := by
  have writes : Stable (allowedWrites s) u.mem v.mem := by
    intro x hx
    apply reply.changes
    · exact fun hit => hx (.inr hit)
    · rw [h.stack,geometry]
      exact fun hit => hx (.inl (.inr (.inr (.inr hit))))
  exact ⟨reply.resume.trans h.resume,reply.live,combine h.keep reply.keep,
    by rw [reply.stack,h.stack,geometry],
    h.saved.transition e writes (fun _ _ => rfl)⟩

end Libp2p.ShellAcceptOne.X86_64.Windows
