import Proofs.QuicEmitRISCV64Carry
noncomputable section
namespace Libp2p.QuicEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement

open SeenFind (AtByte)
variable {m n : Machine} {rs : List Record} {z : Spot}


theorem tailWord (c : Call) (i : Nat) (lo : 112 ≤ i) (hi : i+8 ≤ 144) :
    ∀ x, AtByte (c.frame+word i) 8 x → c.rest x := by
  rintro _ ⟨⟨j,hj⟩,rfl⟩
  exact .inl ⟨i+j,by omega,by omega,by simp only [word,address,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem localWord (e : Boundary c p s) (i : Nat) (al : i%8=0) (hi : i+8 ≤ 144) :
    Private p c.scratch (c.frame+word i) :=
  privateOf (fun j hj => .inl (stackWord e ⟨i,al,hi,rfl⟩ j hj))
    (e.contiguous _ (.inl ⟨i,al,hi,rfl⟩))

theorem actionWord (e : Boundary c p s) : ∀ x, AtByte c.actions 8 x → c.rest x := by
  rintro _ ⟨⟨j,hj⟩,rfl⟩
  exact .inr (.inr (.inl (region_contains_offset _ e.actionValid j hj)))

theorem stackAfter (e : Boundary c p s) (m : Machine) (v : Word)
    {a : Word} (ok : c.writable a) (i j : Nat) (hi : i+8 ≤ j) (hj : j+8 ≤ 144)
    (eq : a = c.frame+word j) :
    loadWord p (storeWord p m a v) (c.frame+word i) = loadWord p m (c.frame+word i) := by
  subst a
  apply preserved e ok (fun _ x => .inl (framePart e (by omega) x))
  rintro _ ⟨⟨k,hk⟩,rfl⟩ ⟨⟨l,hl⟩,eq⟩
  simp only [address,word,BitVec.add_assoc,BitVec.add_right_inj] at eq
  have := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at this
  omega

theorem afterPayload (e : Boundary c p s) (m : Machine) (v : Word)
    {g : Cursor} (valid : Ready c.q g) (i : Nat) (hi : i+8 ≤ g.room.toNat) (al : i%8=0) :
    loadWord p (storeWord p m (c.buffers.pos c.q g+word i) v) (c.buffers.stream c.q+88) =
      loadWord p m (c.buffers.stream c.q+88) := by
  have hf := streamField c.q 88 (by decide) (by decide)
  have a := recordField valid i al hi
  have bound : c.q.slot+88+8 ≤ c.q.events+(g.pos + i) := by
    have inside := c.q.pick.inside
    have cap := valid.table
    unfold Request.slot Slot.recordOffset
    rw [c.q.pick.stream]
    change _ + _ * 368 + 88 + 8 ≤ _
    omega
  have slot : c.buffers.stream c.q+88 = c.state+word (c.q.slot+88) := by
    simp [Addresses.stream,Call.buffers,word,BitVec.ofNat_add,BitVec.add_assoc]
  have recAt : c.buffers.pos c.q g+word i = c.state+word (c.q.events+(g.pos + i)) := by
    simp [Addresses.pos,Addresses.events,Call.buffers,word,BitVec.ofNat_add,BitVec.add_assoc]
  rw [slot,recAt]
  apply preserved e (.inr (.inr ⟨_,a,rfl⟩)) (fun _ x => .inr (.inl (statePart e hf x)))
  rintro _ ⟨⟨k,hk⟩,rfl⟩ ⟨⟨l,hl⟩,eq⟩
  simp only [address,word,BitVec.add_assoc,BitVec.add_right_inj] at eq
  have := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at this
  have := c.q.pick.valid.representable
  unfold Fits at a hf
  omega

theorem stateOffset (e : Boundary c p s) (m : Machine) (v : Word)
    {a : Word} (ok : c.localWord a) :
    loadWord p (storeWord p m a v) (c.state+1504) = loadWord p m (c.state+1504) :=
  readState e (privateOf (fun j hj => .inl (stackWord e ok j hj))
    (e.contiguous _ (.inl ok)) m v) 1504 (stateField c.q 1504 (by decide) (by decide))

theorem notNull (e : Boundary c p s) {g : Cursor} (v : Ready c.q g) (space : 24 ≤ g.room.toNat) :
    c.buffers.pos c.q g ≠ 0 := by
  have bound : c.state.toNat + c.q.extent ≤ 2^64 := e.stateValid
  simpa only [Call.buffers,Addresses.events,Addresses.pos,BitVec.add_assoc] using recordNonzero v space bound

end Libp2p.QuicEmit.RISCV64
