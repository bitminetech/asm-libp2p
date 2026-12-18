import Models.ShellAcceptPendingARM64WindowsOption
import Proofs.ShellAcceptPendingARM64WindowsOpen
namespace Libp2p.ShellAcceptPending.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}


theorem optionSource (s : State) (q : Request) (m : Memory) (back : Word) :
    SameSource s m (outgoing s (optionMem s q m) back) := by
  have fresh : SameSource s m (optionMem s q m) := by
    have w := (reflStable (fun x => Contains (frame s+200) 8 x) m).word
      (p:=frame s+200) (v:=1) (fun _ hit => hit)
    intro j hj
    apply w.2.2.2
    intro hit
    · obtain ⟨⟨x,hx⟩,eq⟩ := hit
      change frame s + word 64 + word j = frame s + word 200 + word x at eq
      simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
      have z := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat] at z
      omega
  exact fresh

theorem optionEffects (_e : Boundary b s q) {u v : State} (reply : OptionReply q u v)
    (_stk : u.sp = frame s) :
    Stable (Temporary s q) u.mem v.mem ∧ SameSource s u.mem v.mem := by
  constructor
  · refine ⟨reply.perms,reply.readable,reply.writable,?_⟩
    intro x free
    apply reply.changes x
  · intro j hj
    apply reply.changes

end Libp2p.ShellAcceptPending.ARM64.Windows
