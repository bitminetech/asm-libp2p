import Proofs.ShellFlushRISCV64Entries
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

def Body (p : Placement) (q : Args) := InRange p (payload q) q.used

theorem bodyInside {x : Address} (h : Body p state x) : Buffer p state x := by
  rcases h with ⟨j,hj,rfl⟩
  refine ⟨32+j,by unfold Args.extent; omega,?_⟩
  simp only [payload,word,BitVec.add_assoc,BitVec.ofNat_add]
  rfl

theorem bodySame (fr : Copy.RISCV64.Frame p ⟨payload state,state.used⟩ t v) :
    Same (Body p state) t v := by
  intro x away
  apply fr.outside
  rintro ⟨a,⟨lo,hi⟩,rfl⟩
  change (payload state).toNat ≤ a.toNat at lo
  change a.toNat < (payload state).toNat + state.used at hi
  apply away
  refine ⟨a.toNat - (payload state).toNat,by omega,?_⟩
  congr 1
  have e := congrArg (BitVec.ofNat 64) (Nat.add_sub_of_le lo)
  rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.ofNat_toNat] at e
  exact e.symm

theorem shiftBytes (b : Boundary p s base state stop) (linked : Linked p s base state)
    {n : Nat} (same : Same (Temp p state) s t) (frame : Same (Body p state) t v)
    (bytes : Copy.RISCV64.memoryView p v = ShellMove.reference (Copy.RISCV64.memoryView p t)
        (payload state).toNat state.used n) : Shifted p s state n v := by
  refine ⟨fun x away sep => (frame x sep).trans (same x away),?_⟩
  have lim := (payloadPos b linked).2.1
  have get (m : Machine) (j : Nat) (hj : j < state.used) :
      Copy.RISCV64.memoryView p m ((payload state).toNat+j) =
        UInt8.ofBitVec ((p.view m).byteAt (payload state + word j)) := by
    rw [Copy.RISCV64.memoryView,if_pos (by omega),BitVec.ofNat_add,BitVec.ofNat_toNat]
    rfl
  intro j hj
  let k := if j < state.used - n then n+j else j
  have hk : k < state.used := by unfold k;split <;> omega
  have eq : Copy.RISCV64.memoryView p v ((payload state).toNat+j) =
      Copy.RISCV64.memoryView p t ((payload state).toNat+k) := by
    rw [bytes,ShellMove.reference]
    unfold k
    split <;> split <;> first | omega | (congr 1 <;> omega)
  rw [get v j hj,get t k hk] at eq
  refine (congrArg UInt8.toBitVec eq).trans ?_
  exact congrArg (fun x : Option (BitVec 8) => x.getD 0)
    (same _ (fun temp => b.stackSeparate _ temp (bodyInside ⟨k,hk,rfl⟩)))

theorem bodyHandle (b : Boundary p s base state stop) (h : Same (Body p state) t v) :
    readAt p v (state.ctx+8) = readAt p t (state.ctx+8) := by
  apply Same.read h
  rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩
  change p.physical (state.ctx+word 8+word i) =
    p.physical (state.ctx+word 32+word j) at eq
  simp only [word,BitVec.add_assoc,← BitVec.ofNat_add] at eq
  have := b.distinct (8 + i) (by unfold Args.extent; omega)
    (32+j) (by unfold Args.extent; omega) eq
  omega

theorem Header.keep {n : Nat} {P : Address → Prop} (b : Boundary p s base state stop)
    (h : Header p state t n) (same : Same P t v)
    (sep : ∀ x, ListRegion p state x → ¬P x) : Header p state v n := by
  have field (i : Nat) (hi : i+8 ≤ 24) :
      readAt p v (state.events+word i) = readAt p t (state.events+word i) := by
    apply Same.read same
    rintro _ ⟨j,hj,rfl⟩
    have := b.valid.header
    have bound := b.valid.within
    unfold ShellConnEvent.Request.cursor at bound
    apply sep
    refine ⟨i+j,by omega,?_⟩
    simp only [word,BitVec.add_assoc,BitVec.ofNat_add]
  have zero := field 0 (by decide)
  rw [show word 0 = 0#64 by rfl,BitVec.add_zero] at zero
  exact ⟨zero.trans h.extent,(field 8 (by decide)).trans h.offset,
    (field 16 (by decide)).trans h.count⟩

theorem Header.fromTemp (b : Boundary p s base state stop)
    (h : Same (Temp p state) s t) : Header p state t state.request.count :=
  Header.keep b ⟨b.extentRead,b.offsetRead,b.countRead⟩ h (fun x hx => (b.eventSeparate x hx).2)

end Libp2p.ShellFlush.RISCV64
