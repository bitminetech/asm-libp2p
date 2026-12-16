import Proofs.StreamQueueARM64Commit
namespace Libp2p.StreamQueue.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


def Writable (s : State) (q : Request) (a : Word) :=
  owned s q a ∧ s.mem.canWrite a 1 = true
def Readable (s : State) (q : Request) (a : Word) :=
  ¬owned s q a ∧ s.mem.canRead a 1 = true

def copyPC (b : Word) (n : Nat) := if n = 0 then b+132 else b+108

theorem copyOne (e : CallBoundary b s q) {a d : Word} {n : Nat} {x : Byte}
    (ht : Held s t (b+108) a d (word (n+1))) (st : Stable (owned s q) s.mem t.mem)
    (dw : Writable s q d) (fit : n+1 < 2^64)
    (ar : Readable s q a) (byte : s.mem.read8 a = x) :
    ∃ u, Segment b t (copyStep b a d) u ∧ Held s u (copyPC b n) (a+1) (d+1) (word n) ∧
      u.mem = Memory.write8 t.mem d x ∧ Stable (owned s q) s.mem u.mem := by
  have im := loaded e st
  obtain ⟨⟨live,sp,am,regs⟩,pc,source,cur,val⟩ := ht
  have wh := byteStable st dw.1 x
  have im2 := loaded e wh
  have gw := (st.2.2.1 _ _).trans dw.2
  have payload := (st.read8 a ar.1).trans byte
  have gr := st.2.1 _ _ ar.2
  have dec : word (n+1) + 18446744073709551615#64 = word n := by
    simp [word,BitVec.ofNat_add,BitVec.add_assoc]
  have zero : word n = 0#64 ↔ n = 0 := by
    constructor
    · intro eq
      have v := congrArg BitVec.toNat eq
      rw [GSAlloc.exactWord (by omega)] at v
      exact v
    · rintro rfl; rfl
  simp [src,State.readReg64,RegFile.read] at source cur val
  let xs : List (Fin 38) := [27, 28, 29, 30, 31, 32]
  have check : Located b t xs ∧ trace b t xs = copyStep b a d ∧
      Held s (roll b t xs) (copyPC b n) (a+1) (d+1) (word n) ∧ (roll b t xs).mem = Memory.write8 t.mem d x := by
    simp (config := {decide := true}) [xs,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.spAligned,RegFile.read,RegFile.write,Reg.lr,Reg.x29,allowed,Fixed,Kept,State.setPState,
      ptr,arg,src,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,extendVal,
      BitVec.sub_eq_add_neg,BitVec.add_assoc,pc,sp,live,im,
      Held,copyStep,copyPC,im2,gw,payload,gr,source,cur,val,dec,zero]
    by_cases z : n = 0 <;> simp [z]
    all_goals constructor
    all_goals first | (simp [ambient,sp,live] at am ⊢; exact am) | skip
    all_goals intro i hi a d
    all_goals have g := regs i hi a d
    all_goals simpa [State.readReg64,RegFile.read,smallReg (j:=0#5) hi (by decide),smallReg (j:=1#5) hi (by decide),smallReg (j:=2#5) hi (by decide),smallReg (j:=3#5) hi (by decide),smallReg (j:=4#5) hi (by decide),smallReg (j:=5#5) hi (by decide),smallReg (j:=6#5) hi (by decide),smallReg (j:=7#5) hi (by decide),d] using g
  obtain ⟨loc,tr,ready⟩ := check
  have run := loc.run
  rw [tr] at run
  obtain ⟨held,m⟩ := ready
  exact ⟨_,run,held,m,by rw [m]; exact wh⟩

end Libp2p.StreamQueue.ARM64
