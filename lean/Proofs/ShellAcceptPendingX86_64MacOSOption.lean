import Models.ShellAcceptPendingX86_64MacOSOption
import Proofs.ShellAcceptPendingX86_64MacOSOpen
namespace Libp2p.ShellAcceptPending.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}


theorem optionSource (s : Cpu) (q : Request) (m : Mem) (back : Word) :
    SameSource s m (outgoing s (optionMem s q m) back) := by
  have fresh : SameSource s m (optionMem s q m) := by
    have w := (reflStable (fun x => Region (frame s+200) 8 x) m).word
      (p:=frame s+200) (v:=1) (fun _ hit => hit)
    intro j hj
    apply w
    intro hit
    · obtain ⟨x,hx,eq⟩ := hit
      change frame s + word 48 + word j = frame s + word 200 + word x at eq
      simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
      have z := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat] at z
      omega

  apply fresh.trans
  have st : Stable (Region (link s) 8) (optionMem s q m) (outgoing s (optionMem s q m) back) :=
    (reflStable (Region (link s) 8) _).word (v:=back) (p:=link s) (fun _ hit => hit)
  intro j hj
  apply st
  rintro ⟨k,hk,eq⟩
  have shift : desc s = link s+word 56 := by
    simp [desc,link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rw [shift] at eq
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega

theorem optionEffects (e : Boundary r b s q) {u v : Cpu} (reply : OptionReply q u v)
    (_stk : u.regs.rsp = link s) :
    Stable (Temporary s q) u.mem v.mem ∧ SameSource s u.mem v.mem := by
  constructor
  · intro x free
    apply reply.changes x
    exact fun x => free (.inr (.inr x))
  · intro j hj
    apply reply.changes
    intro hit
    apply e.saveFree _ (.inr hit)
    change Region (frame s) 296 (frame s+word 48+word j)
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact ⟨48+j,by omega,rfl⟩

end Libp2p.ShellAcceptPending.X86_64.MacOS
