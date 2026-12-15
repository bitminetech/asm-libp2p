import Requirements.PBBytes
import Proofs.VarintPut
namespace Libp2p.PBBytes
open EthLib.Networking.Encoding

theorem wire_eq (v : Word) : wire v = VarintPut.machineBytes 10 v := by
  rw [wire,← VarintPut.machineBytes_eq_reference]

theorem ref_eq (q : Request) :
    reference q = wire q.key ++ wire q.value ++ q.bytes := by
  have key : VarintPut.reference (UInt64.ofBitVec q.key) = Protobuf.encodeKey q.field.toNat 2 :=
    PBHead.key_matches_caller q.field
  simp only [reference,wire,key,Protobuf.encodeRecord,Protobuf.Value.wireType,Protobuf.encodeValue,
    ByteArray.size,List.size_toArray,List.length_map,List.map_append,List.append_assoc]
  congr 1
  change _ ++ ((q.bytes.map UInt8.ofBitVec).map UInt8.toBitVec) = _
  simp [List.map_map,Function.comp_def]
  rfl

theorem length_eq (q : Request) : (reference q).length = q.total := by
  rw [ref_eq,List.length_append,List.length_append]; rfl

theorem wire_bound (v : Word) : (wire v).length ≤ 10 := by
  rw [wire,List.length_map]
  exact VarintPut.reference_length_le _

theorem add_succ (a : Word) (n : Nat) : address a (n+1) = address (a+1) n := by
  simp [address,word,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_comm (1#64)]

theorem emit_append {M : Type} (put : M → Word → Byte → M) (a : Word) (m : M) (x y : List Byte) :
    emit put a m (x++y) = emit put (address a x.length) (emit put a m x) y := by
  induction x generalizing a m with
  | nil => simp [emit,address,word]
  | cons x xs ih => rw [List.cons_append,emit,ih,List.length_cons,add_succ,emit]

theorem digits (fuel : Nat) (v : Word) (_fits : v.toNat < 128^fuel) (pos : 0 < fuel) :
    0 < (VarintPut.machineBytes fuel v).length := by
  cases fuel with
  | zero => omega
  | succ f => rw [VarintPut.machineBytes]; split <;> simp

theorem smaller {fuel : Nat} {v : Word} (fits : v.toNat < 128^(fuel+1)) (big : ¬v.toNat < 128) :
    (v >>> 7).toNat < 128^fuel ∧ 0 < fuel := by
  rw [Nat.pow_succ] at fits
  rw [VarintPut.shift_ethlib]
  exact ⟨by omega,by cases fuel <;> simp_all <;> omega⟩

theorem allFit (v : Word) : v.toNat < 128^10 := by have := v.isLt; omega

end Libp2p.PBBytes
