import Proofs.StreamQueueX86_64Commit
namespace Libp2p.StreamQueue.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



def Writable (r : Rights) (s : Cpu) (q : Request) (a : Word) :=
  owned s q a ∧ r.write a 1
def Readable (r : Rights) (s : Cpu) (q : Request) (a : Word) :=
  ¬owned s q a ∧ r.read a 1

def copyPC (b : Word) (n : Nat) := if n = 0 then b+131 else b+111

theorem copyOne (e : Boundary r b s q) {a d : Word} {n : Nat} {x : Byte}
    (ht : Held s t (b+111) a d (word (n+1))) (st : Stable (owned s q) s.mem t.mem)
    (dw : Writable r s q d) (fit : n+1 < 2^64)
    (ar : Readable r s q a) (byte : s.mem.read a = x) :
    ∃ u, Segment r b t (copyStep b a d) u ∧ Held s u (copyPC b n) (a+1) (d+1) (word n) ∧
      u.mem = Mem.write t.mem d x ∧ Stable (owned s q) s.mem u.mem := by
  have im := loaded e st
  obtain ⟨⟨live,kept⟩,sp,pc,source,cur,val⟩ := ht
  have wh := byteStable st dw.1 x
  have im2 := loaded e wh
  have gw := dw.2
  have payload := (st a ar.1).trans byte
  have gr := ar.2
  have can : canonical (b + 111#64) = true := e.loopPC
  have trim : Value.trunc .d (x.setWidth 64) = x.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    simp [Value.trunc, Size.mask, BitVec.toNat_and, BitVec.toNat_setWidth]
    have h := x.isLt
    have eq := Nat.and_two_pow_sub_one_eq_mod (x.toNat) 32
    rw [show 2^32 - 1 = 4294967295 by decide, Nat.mod_eq_of_lt (show x.toNat < 2^32 by omega)] at eq
    rw [Nat.mod_eq_of_lt (show x.toNat < 2^64 by omega)]
    exact eq
  have dec : word (n+1) + 18446744073709551615#64 = word n := by
    simp [word,BitVec.ofNat_add,BitVec.add_assoc]
  have zero : word n = 0#64 ↔ n = 0 := by
    constructor
    · intro eq
      have v := congrArg BitVec.toNat eq
      rw [GSAlloc.exactWord (by omega)] at v
      exact v
    · rintro rfl; rfl
  have last : word (n+1) = 1#64 ↔ n = 0 := by
    constructor
    · intro eq
      have v := congrArg BitVec.toNat eq
      rw [GSAlloc.exactWord fit] at v
      change n+1 = 1 at v
      omega
    · rintro rfl; rfl
  simp [src] at source
  let xs : List (Fin 41) := [30, 31, 32, 33, 34, 35]
  have check : Located b t xs ∧ trace t xs = copyStep b a d ∧
      Held s (roll t xs) (copyPC b n) (a+1) (d+1) (word n) ∧ (roll t xs).mem = Mem.write t.mem d x := by
    simp [Fixed,Kept,xs,roll,trace,Located,effect,load,store,plus,callEffect,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,BitVec.sub_eq_add_neg,BitVec.add_assoc,writeWord,
      ShellSize.X86_64.trunc_quad,IdxDel.X86_64.zeroFlag,OnStreamClose.X86_64.neFlag,
      ptr,arg,src,live,pc,sp,im,
      Held,copyStep,copyPC,im2,gw,payload,gr,source,cur,val,dec,zero,can,trim,last]
    by_cases z : n = 0 <;> simp [z] <;> exact kept
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [copyStep,permits]
    exact ⟨gr,gw⟩
  have run := loc.run e.code grant
  rw [tr] at run
  obtain ⟨held,m⟩ := ready
  exact ⟨_,run,held,m,by rw [m]; exact wh⟩

end Libp2p.StreamQueue.X86_64
