import Models.ShellAcceptPendingX86_64WindowsOption
import Proofs.ShellAcceptPendingX86_64WindowsOpen
namespace Libp2p.ShellAcceptPending.X86_64.Windows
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
    have w := (reflStable (fun x => Region (frame s+200) 8 x ∨ Region (frame s+32) 8 x) m).word
      (p:=frame s+200) (v:=1) (fun _ hit => .inl hit)
    have w := w.word (p:=frame s+32) (v:=4) (fun _ hit => .inr hit)
    intro j hj
    apply w
    rintro (hit|hit)
    · obtain ⟨x,hx,eq⟩ := hit
      change frame s + word 48 + word j = frame s + word 200 + word x at eq
      simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
      have z := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat] at z
      omega
    · obtain ⟨x,hx,eq⟩ := hit
      change frame s + word 48 + word j = frame s + word 32 + word x at eq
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

theorem optionEffects (_e : Boundary r b s q) {u v : Cpu} (reply : OptionReply q u v)
    (stk : u.regs.rsp = link s) :
    Stable (Temporary s q) u.mem v.mem ∧ SameSource s u.mem v.mem := by
  constructor
  · intro x free
    apply reply.changes x

    rw [stk,link,BitVec.sub_add_cancel]
    rintro ⟨j,hj,rfl⟩
    apply free
    left
    let k := j/8*8
    have low : k ≤ 24 := by unfold k;omega
    refine spaceSlot s k (by omega) (by omega) _ ⟨j%8,by omega,?_⟩
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    have : j = k+j%8 := by unfold k;omega
    exact congrArg (fun n => frame s + word n) this
  · intro j hj
    apply reply.changes

    rw [stk,link,BitVec.sub_add_cancel]
    rintro ⟨k,hk,eq⟩
    change frame s + word 48 + word j = frame s + word k at eq
    simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
    have z := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat] at z
    omega

end Libp2p.ShellAcceptPending.X86_64.Windows
