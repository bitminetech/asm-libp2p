import Proofs.ShellFlushARM64Copy
import Proofs.ShellFlushARM64MacOSReportEvent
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


theorem inBody {x : Word} (h : Copy.Within (payload s).toNat (used s) x.toNat) :
    Body s x := by
  obtain ⟨lo,hi⟩ := h
  let j := x.toNat-(payload s).toNat
  have small : j < used s := by unfold j;omega
  refine ⟨⟨j,small⟩,?_⟩
  have eq := congrArg (BitVec.ofNat 64) (Nat.add_sub_of_le lo)
  rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.ofNat_toNat] at eq
  exact eq.symm

theorem bodyEntry {x : Word} (h : Body s x) : entry s x :=
  slice (k:=32) (n:=used s) (Nat.le_refl _) h

theorem bodyApart (e : Boundary τ b s q l) (x : Word) (h : Body s x) :
    ¬Contains (context s) 16 x ∧ ¬Contains (events s) 24 x := by
  constructor
  · obtain ⟨⟨j,hj⟩,rfl⟩ := h
    rintro ⟨⟨k,hk⟩,eq⟩
    change context s + word 32 + word j = context s + word k at eq
    simp only [word,BitVec.add_assoc,BitVec.add_right_inj,← BitVec.ofNat_add] at eq
    have hi := e.limit
    have he := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat] at he
    omega
  · intro hit
    apply e.distinct x (bodyEntry h)
    apply slice (k:=0) (n:=24) (by have := headerSize e;omega)
    simpa [word] using hit

theorem bodyRead (e : Boundary τ b s q l) (st : Stable (temporary τ s) s.mem m) (j : Nat) (hj : j < used s) :
    Copy.ARM64.byteView m ((payload s).toNat+j) = Copy.ARM64.byteView s.mem ((payload s).toNat+j) := by
  have hit : Body s (payload s+word j) := ⟨⟨j,hj⟩,rfl⟩
  have away : ¬temporary τ s (payload s+word j) :=
    fun temp => e.stackFree _ temp (.inl (bodyEntry hit))
  have eq := st.read8 _ away
  simp only [Copy.ARM64.byteView,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  exact congrArg UInt8.ofBitVec eq

theorem shifted (e : Boundary τ b s q l) (st : Stable (temporary τ s) s.mem m)
    (frame : Stable (Body s) m n) {sent : Nat}
    (bytes : Copy.ARM64.Shadow n (ShellMove.reference (Copy.ARM64.byteView m)
      (payload s).toNat (used s) sent)) : Shifted τ s sent n := by
  refine ⟨fun p temp away => (frame.2.2.2 p away).trans (st.2.2.2 p temp),?_⟩
  intro j hj
  have bound := e.bounds
  have hp : (payload s).toNat = (context s).toNat+32 := by
    rw [payload,BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change (context s).toNat+32 < 2^64;omega)
  rw [bytes _ (by omega),ShellMove.reference]
  by_cases fits : j < used s - sent
  · rw [if_pos (by omega),if_pos fits,Nat.add_sub_cancel_left,Nat.add_assoc]
    exact bodyRead e st _ (by omega)
  · rw [if_neg (by omega),if_neg fits]
    exact bodyRead e st j hj

variable {sent : Nat}

theorem compacted (fit : sent ≤ used s) (dest : u.readReg64 (.gpr 2) = payload s)
    (call : Copy.ARM64.Entry (moveBase b) u 0 (used s))
    (job : (Copy.ARM64.readJob u).toJob = ShellMove.job (used s) sent) :
    ∃ v, Copy.ARM64.Serial (moveBase b) u v ∧ Preserved u v ∧
      Stable (Body s) u.mem v.mem ∧ Copy.ARM64.Shadow v.mem
        (ShellMove.reference (Copy.ARM64.byteView u.mem) (payload s).toNat (used s) sent) := by

  change u.readReg64 .x2 = payload s at dest
  obtain ⟨v,run,_,⟨pc,live,same,reg⟩,⟨_,bytes⟩,_⟩ := Copy.ARM64.serialExecution call
  have sp := congrArg (fun s : State => s.sp) same
  have tp := congrArg (fun s : State => s.tpidrEl0) same
  have kept : Kept u v := by
    refine ⟨fun j lo _ => reg j (by omega),?_,tp⟩
    intro j _ _
    have eq := congrArg (fun s : State => (s.readVReg128 j).setWidth 64) same
    exact eq
  unfold Copy.ARM64.expected at bytes
  rw [job,dest,ShellMove.compact _ _ _ _ _ fit] at bytes
  refine ⟨v,run,⟨kept,pc,sp,live⟩,?_,bytes⟩
  apply localRun run
  intro ev he a ha write j hj
  obtain ⟨small,whereAt⟩ := Copy.ARM64.callAccess call he ha j hj
  rw [if_pos write,dest] at whereAt
  apply inBody
  rw [BitVec.toNat_add,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
    Nat.mod_eq_of_lt small]
  exact whereAt

end Libp2p.ShellFlush.ARM64.MacOS
