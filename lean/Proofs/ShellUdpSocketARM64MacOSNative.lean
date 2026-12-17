import Proofs.ShellUdpSocketARM64MacOSEntry
import Requirements.ShellUdpSocketARM64MacOSEqual
namespace Libp2p.ShellUdpSocket.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {τ : Word} {b : Word} {s t u v : State} {m n : Memory} {fd : Word} {err : Code}

theorem execute {xs : List (Fin 30)} {es : List Observation} {post : State → Prop}
    (h : Located b v xs ∧ trace b v xs = es ∧ post (roll b v xs)) :
    ∃ u, Single b v es u ∧ post u := by
  obtain ⟨l,tr,o⟩ := h
  subst es
  exact ⟨_,⟨l.run,fun _ g => segment_unique g l.run rfl⟩,o⟩


structure Waiting (τ : Word) (s : State) (u : State) (dest back : Word) : Prop where
  pc : u.pc = dest
  live : u.status = .Running
  keep : Retained s u
  stack : u.sp = frame s
  saved : Saved τ s u.mem
  resume : u.readReg64 .lr = back

structure Resumed (τ : Word) (s : State) (v : State) (dest : Word) : Prop where
  pc : v.pc = dest
  live : v.status = .Running
  keep : Retained s v
  stack : v.sp = frame s
  saved : Saved τ s v.mem

variable {dest back : Word}

theorem combine (x : Retained s u) (y : Kept u v) : Retained s v := by
  exact ⟨fun j lo hi => (y.1 j lo (by omega)).trans (x.1 j lo hi),
    fun j lo hi => (y.2.1 j lo hi).trans (x.2.1 j lo hi),y.2.2.trans x.2.2⟩

theorem Waiting.native (e : Boundary τ b s) (h : Waiting τ s u dest back)
    (exec : s.mem.canExec dest 4 = true) : Native dest back u := by
  refine ⟨h.pc,h.live,h.resume,by rw [h.stack];exact geometry e,?_⟩
  rw [h.pc]
  simpa only [Memory.canExec,Memory.allPerm,h.saved.1.1] using exec

theorem Waiting.changes (_h : Waiting τ s u dest back) (reply : Reply τ u v) : Stable (work τ s) u.mem v.mem := by
  refine ⟨reply.perms,reply.readable,reply.writable,fun x hx => reply.changes x (fun g => hx (.inr g))⟩

theorem Waiting.resumeAt (e : Boundary τ b s) (h : Waiting τ s u dest back) (reply : Reply τ u v) :
    Resumed τ s v back :=
  ⟨reply.resume.trans h.resume,reply.live,combine h.keep reply.keep,
    reply.stack.trans h.stack,h.saved.work e (h.changes reply)⟩

end Libp2p.ShellUdpSocket.ARM64.MacOS
