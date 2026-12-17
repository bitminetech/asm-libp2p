import Proofs.ShellDropARM64LinuxExit
namespace Libp2p.ShellDrop.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory} {l : Lease} {q : Request}
open ShellConnEvent

theorem combine (x : Retained s u) (y : Kept u v) : Retained s v := by
  exact ⟨fun j lo hi => (y.1 j lo (by omega)).trans (x.1 j lo hi),
    fun j lo hi => (y.2.1 j lo hi).trans (x.2.1 j lo hi),y.2.2.trans x.2.2⟩

theorem ready (e : Boundary b s l q) (h : AtClose b s l q u) :
    CloseReady b l u := by
  obtain ⟨ip,alive,_,stk,mem,fd,back⟩ := h
  have st : Stable (owned s q) s.mem u.mem := by rw [mem]; exact resultOK e
  have exec (p : Word) (n : Nat) (g : s.mem.canExec p n = true) : u.mem.canExec p n = true := by
    unfold Memory.canExec at *
    induction n generalizing p with
    | zero => exact g
    | succ n ih =>
      simp only [Memory.allPerm,Bool.and_eq_true,st.1] at g ⊢
      exact ⟨g.1,ih _ g.2⟩
  refine ⟨e.sole,ip,alive,fd,by rw [stk];exact e.stackAlignment,
    by rw [ip];exact exec _ _ e.apiCode,back.1,?_⟩
  rw [ip]
  exact fetch_instruction (loaded e st) ⟨25,by decide⟩

theorem completed (h : AtClose b s l q u) (reply : Reply u v) :
    v.pc = resume b ∧ v.status = .Running ∧ Retained s v ∧ v.sp = frame s ∧ FinalMemory s q v.mem ∧ v.readReg64 .lr = s.readReg64 .lr := by
  obtain ⟨ip,_,held,stk,mem,_,back⟩ := h
  refine ⟨?_,reply.live,combine held reply.keep,?_,?_,reply.link.trans back.2⟩
  · rw [reply.resume,ip];simp [api,resume,BitVec.add_assoc]
  · exact reply.stack.trans stk
  · exact reply.memory.trans mem

end Libp2p.ShellDrop.ARM64.Linux
