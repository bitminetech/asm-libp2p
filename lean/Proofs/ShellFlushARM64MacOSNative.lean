import Proofs.ShellFlushARM64MacOSWorkspace
namespace Libp2p.ShellFlush.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {τ : Word} {q : ShellConnEvent.Request} {l : ShellDrop.Lease}


variable {dest back x d err : Word} {off : Nat}

theorem Held.combine (h : Held s u) (k : Kept u v) : Held s v := by

  exact ⟨fun j lo => (k.1 j (by omega) (by omega)).trans (h.1 j lo),
    fun j lo hi => (k.2.1 j lo hi).trans (h.2.1 j lo hi),k.2.2.trans h.2.2⟩

theorem cursor.keep (h : cursor s x d err u) (k : Kept u v) : cursor s x d err v := by
  obtain ⟨c,e,a,b,g⟩ := h
  exact ⟨(k.1 19 (by decide) (by decide)).trans c,
    (k.1 20 (by decide) (by decide)).trans e,
    (k.1 21 (by decide) (by decide)).trans a,
    (k.1 22 (by decide) (by decide)).trans b,
    (k.1 23 (by decide) (by decide)).trans g⟩

theorem outgoingStable (s : State) (m : Memory) (pc : Word) :
    Stable (Workspace τ s) m (outgoing s m pc) :=
  reflStable _ _

theorem nativeReady (e : Boundary τ b s q l) (safe : Stable (owned τ s q) s.mem u.mem)
    (atCall : AtCall s dest back x d err u)
    (permission : s.mem.canExec dest 4 = true) :
    Native b dest back u := by
  obtain ⟨ip,live,_,stk,ret,_⟩ := atCall
  have exec (p : Word) (n : Nat) (g : s.mem.canExec p n = true) : u.mem.canExec p n = true := by
    unfold Memory.canExec at *
    induction n generalizing p with
    | zero => exact g
    | succ n ih =>
      simp only [Memory.allPerm,Bool.and_eq_true,safe.1] at g ⊢
      exact ⟨g.1,ih _ g.2⟩
  refine ⟨ip,live,by rw [stk];exact aligned e,by rw [ip];exact exec _ _ permission,ret⟩

theorem resumeAt (e : Boundary τ b s q l) (atCall : AtCall s dest (b+word off) x d err u)
    (reply : Resume τ u v) :
    StateAt b s off v.mem v ∧ cursor s x d err v ∧ Stable (Workspace τ s) u.mem v.mem := by
  obtain ⟨ip,live,held,stk,ret,c⟩ := atCall
  refine ⟨⟨reply.resume.trans ret,reply.live,?_,held.combine reply.keep,rfl⟩,cursor.keep c reply.keep,?_⟩
  · exact reply.stack.trans stk
  · exact ⟨reply.perms,reply.readable,reply.writable,fun x no => reply.changes x (fun hit => no (tlsInside e _ hit))⟩

theorem dataStable (e : Boundary τ b s q l) (h : Stable (temporary τ s) s.mem m)
    (i j : Nat) (hi : i+j < used s) :
    m.cells (payload s + word i + word j) = s.mem.cells (payload s + word i + word j) := by
  apply h.2.2.2
  intro hit
  apply e.stackFree _ hit
  left
  refine ⟨⟨32+i+j,by omega⟩,?_⟩
  simp [payload,word,BitVec.ofNat_add,BitVec.add_assoc]

end Libp2p.ShellFlush.ARM64.MacOS
