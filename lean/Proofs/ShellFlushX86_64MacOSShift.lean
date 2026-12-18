import Proofs.ShellFlushX86_64Copy
import Proofs.ShellFlushX86_64MacOSReportEvent
namespace Libp2p.ShellFlush.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {τ : Word} {q : ShellConnEvent.Request} {l : ShellDrop.Lease}


theorem inBody {x : Word} (h : Copy.Within (payload s).toNat (used s) x.toNat) :
    Body s x := by
  obtain ⟨lo,hi⟩ := h
  let j := x.toNat-(payload s).toNat
  have small : j < used s := by unfold j;omega
  refine ⟨j,small,?_⟩
  have eq := congrArg (BitVec.ofNat 64) (Nat.add_sub_of_le lo)
  rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.ofNat_toNat] at eq
  exact eq.symm

theorem bodyEntry {x : Word} (h : Body s x) : entry s x :=
  slice (k:=32) (n:=used s) (Nat.le_refl _) h

theorem bodyApart (e : Boundary r τ b s q l) (x : Word) (h : Body s x) :
    ¬Region (context s) 16 x ∧ ¬Region (events s) 24 x := by
  constructor
  · obtain ⟨j,hj,rfl⟩ := h
    rintro ⟨k,hk,eq⟩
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

theorem bodyRead (e : Boundary r τ b s q l) (st : Stable (temporary τ s) s.mem m) (j : Nat) (hj : j < used s) :
    Copy.X86_64.byteView m ((payload s).toNat+j) = Copy.X86_64.byteView s.mem ((payload s).toNat+j) := by
  have hit : Body s (payload s+word j) := ⟨j,hj,rfl⟩
  have away : ¬temporary τ s (payload s+word j) :=
    fun temp => e.stackFree _ temp (.inl (bodyEntry hit))
  have eq := st _ away
  simp only [Copy.X86_64.byteView,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  exact congrArg UInt8.ofBitVec eq

theorem shifted (e : Boundary r τ b s q l) (st : Stable (temporary τ s) s.mem m)
    (frame : Stable (Body s) m n) {sent : Nat}
    (bytes : Copy.X86_64.Shadow n (ShellMove.reference (Copy.X86_64.byteView m)
      (payload s).toNat (used s) sent)) : Shifted τ s sent n := by
  refine ⟨fun p temp away => (frame p away).trans (st p temp),?_⟩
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

theorem compacted (fit : sent ≤ used s) (dest : u.regs.rdx = payload s)
    (call : Copy.X86_64.Entry (moveBase b) u 0 (used s))
    (job : (Copy.X86_64.readJob u).toJob = ShellMove.job (used s) sent) :
    ∃ v, Copy.X86_64.Serial (moveBase b) u v ∧ Preserved u v ∧
      Stable (Body s) u.mem v.mem ∧ Copy.X86_64.Shadow v.mem
        (ShellMove.reference (Copy.X86_64.byteView u.mem) (payload s).toNat (used s) sent) := by

  obtain ⟨v,_,run,_,⟨pc,live,sp,k0,k1,k2,k3,k4,k5,_⟩,⟨_,bytes⟩,_⟩ := compactExecution call
  have ambientEq := preserved run
  simp only [ambient,Prod.mk.injEq] at ambientEq
  have kept : Kept u v := ⟨k0,k1,k2,k3,k4,k5,ambientEq.1,ambientEq.2.1,by rw [ambientEq.2.2]⟩
  unfold Copy.X86_64.expected at bytes
  rw [job,dest,ShellMove.compact _ _ _ _ _ fit] at bytes
  change Copy.X86_64.Shadow v.mem
    (ShellMove.reference (Copy.X86_64.byteView u.mem) (payload s).toNat (used s) sent) at bytes
  refine ⟨v,run,⟨kept,pc,sp,live⟩,?_,bytes⟩
  intro x away
  have notIn : ¬((payload s).toNat ≤ x.toNat ∧ x.toNat < (payload s).toNat+(used s-sent)) :=
    fun h => away (inBody ⟨h.1,by omega⟩)
  have eq := bytes x.toNat x.isLt
  rw [ShellMove.reference,if_neg notIn] at eq
  simp only [Copy.X86_64.byteView,BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
  exact congrArg UInt8.toBitVec eq

end Libp2p.ShellFlush.X86_64.MacOS
