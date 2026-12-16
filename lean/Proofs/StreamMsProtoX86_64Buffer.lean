import Proofs.StreamMsProtoCodec
import Proofs.StreamQueueX86_64Memory
namespace Libp2p.StreamMsProto.X86_64
open X86
open PeerEvict.X86_64 (readStored)
open StreamQueue.X86_64 (wordStable self byteStable keep)

theorem separate {i j : Nat} (a : Word) (hi : i < 144) (hj : j < 144)
    (h : a+word i = a+word j) : i = j := by
  have eq := congrArg BitVec.toNat h
  simp [word,BitVec.toNat_add] at eq
  omega

def buffer (a : Word) : Buffer Mem a where
  load := (fun m => m.readSize .q)
  get := Mem.read
  store := (fun m => m.writeSize .q)
  put := Mem.write
  wordSelf m v := readStored m a v
  byteKeep m v j lo hi := by
    have h := wordStable (a:=a) (v:=v) (self (StreamQueue.Bytes a 8) m) (fun _ x => x)
    have same := h (a+word j) (by
      rintro ⟨i,lt,eq⟩
      have := separate a hi (by omega) eq
      omega)
    exact same
  wordKeep m i v lo hi := by
    apply keep (byteStable (self (fun x => x = a+word i) m) rfl v)
    intro j lt eq
    have := separate (i:=j) (j:=i) a (by omega) hi eq
    omega
  byteStep m i v j _ hi _ hj := by
    split
    · rename_i h; subst j; simp [Mem.read,Mem.write]
    · rename_i ne
      have diff : a+word j ≠ a+word i := fun eq => ne (separate a hi hj eq.symm)
      simp [Mem.read,Mem.write,Ne.symm diff]

end Libp2p.StreamMsProto.X86_64
