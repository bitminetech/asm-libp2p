import Proofs.PeerIdProtoARM64Grants

namespace Libp2p.PeerIdProto.ARM64
open Arm64
open Crypto.ARM64.Imported
variable {b : Word} {d : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000



def authority (b : Word) (s : State) (n : Nat) : Crypto.Baseline.Authority where
  readable := fun p => (callerInput s n).Contains p ∨ (callerStack s).Contains p ∨ (callerImage b).Contains p
  writable := fun p => (callerOutput s).Contains p ∨ (callerStack s).Contains p
  executable := (callerImage b).Contains

theorem view {msg : Crypto.Reference.ByteList} {n : Nat} (e : CallerEntry b s msg n) :
    PermissionViewInputs b s msg n (authority b s n) := by
  have code := e.loaded
  unfold Program.CodeLoaded at code
  refine ⟨e.layout,e.size64,e.accessible,e.headerFits,e.length,e.messageAligned,
    e.digestAligned,e.stackAligned,e.stackAvailable,e.inputValid,e.outputValid,e.stackValid,
    e.imageValid,e.outputInput,e.outputStack,e.outputImage,e.stackInput,e.stackImage,
    fun _ h => .inl h,?_,?_,fun _ h => .inr (.inl h), fun _ h => .inr h, fun _ h => .inl h,
    fun _ h => .inr (.inr h),fun _ h => h,e.sizeValue,e.offsetValue,e.countValue,e.bytes,e.pc,e.running,
    code.1,fun i hi => (code.2.2 i hi).1⟩
  · intro a ha
    exact .inl ⟨ha.1, Nat.lt_of_lt_of_le ha.2 (Nat.add_le_add_left e.headerFits _)⟩
  · intro a ha
    have h := e.layout
    unfold Crypto.Reference.ByteList.WellFormed at h
    have := e.accessible
    have bound : msg.offset + msg.bytes.size ≤ n := by omega
    have fits : (s.readReg64 .x0).toNat + n ≤ 2^64 := e.inputValid
    have positive : 0 < msg.bytes.size := Nat.pos_of_ne_zero (by
      intro hz
      have hi := ha.2
      change _ < _ + msg.bytes.size at hi
      rw [hz] at hi
      exact (Nat.not_lt_of_ge ha.1) hi)
    have eq : (s.readReg64 .x0 + word msg.offset).toNat = (s.readReg64 .x0).toNat + msg.offset := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show msg.offset < 2^64 by omega),
        Nat.mod_eq_of_lt (show (s.readReg64 .x0).toNat + msg.offset < 2^64 by omega)]
    apply Or.inl
    change (s.readReg64 .x0).toNat ≤ a.toNat ∧ a.toNat < (s.readReg64 .x0).toNat + n
    change (s.readReg64 .x0 + word msg.offset).toNat ≤ a.toNat ∧
      a.toNat < (s.readReg64 .x0 + word msg.offset).toNat + msg.bytes.size at ha
    rw [eq] at ha
    constructor <;> omega

theorem strict {msg : Crypto.Reference.ByteList} {n : Nat} (e : CallerEntry b s msg n)
    {obs : List InstructionObservation}
    (ran : runWordsObserved (wholeCallCode (word msg.bytes.size)) s = some (t,obs)) :
    ObservedDataFootprint (strictReadFootprint b s msg) (permissionWriteFootprint s) obs := by
  have perm := view e
  obtain ⟨u,o,res,h⟩ := sha256_logical_safe_strict_reads _ _ _ _ _ perm
  have inputs : SamePublicCall s (logicalState b s msg) :=
    ⟨rfl,rfl,rfl,rfl,(logicalMemory_read64 _ _ _ _).symm⟩
  have tr := sha256_observations_equal _ _ _ _ _ (caller_entry_inputs _ _ _ _ e)
    (permission_view_inputs _ _ _ _ _ perm) inputs rfl _ _ _ _ ran res.observed
  rw [tr.1]
  exact h


end Libp2p.PeerIdProto.ARM64
