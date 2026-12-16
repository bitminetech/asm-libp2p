import Proofs.StreamMsProtoCodec
import Proofs.StreamQueueARM64Memory
namespace Libp2p.StreamMsProto.ARM64
open Arm64
open PeerEvict.ARM64 (readWordWrite)
open StreamQueue.ARM64 (wordStable self byteStable keep)

theorem separate {i j : Nat} (a : Word) (hi : i < 144) (hj : j < 144)
    (h : a+word i = a+word j) : i = j := by
  have eq := congrArg BitVec.toNat h
  simp [word,BitVec.toNat_add] at eq
  omega

def buffer (a : Word) : Buffer Memory a where
  load := Memory.read64
  get := Memory.read8
  store := Memory.write64
  put := Memory.write8
  wordSelf m v := readWordWrite m a v
  byteKeep m v j lo hi := by
    have h := wordStable (a:=a) (v:=v) (self (StreamQueue.Bytes a 8) m) (fun _ x => x)
    have same := h.2.2.2 (a+word j) (by
      rintro ⟨i,lt,eq⟩
      have := separate a hi (by omega) eq
      omega)
    unfold Memory.read8; rw [same]
  wordKeep m i v lo hi := by
    apply keep (byteStable (self (fun x => x = a+word i) m) rfl v)
    intro j lt eq
    have := separate (i:=j) (j:=i) a (by omega) hi eq
    omega
  byteStep m i v j _ hi _ hj := by
    split
    · rename_i h; subst j; simp [Memory.read8,Memory.write8]
    · rename_i ne
      have diff : a+word j ≠ a+word i := fun eq => ne (separate a hi hj eq.symm)
      simp [Memory.read8,Memory.write8,diff]

end Libp2p.StreamMsProto.ARM64
