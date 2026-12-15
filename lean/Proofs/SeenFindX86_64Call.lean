import Proofs.SeenFindX86_64Setup

namespace Libp2p.SeenFind.X86_64
open X86 hiding Region
open IdxFind (Request)
open IdxFind.X86_64 (Rights)
open VarintPut.X86_64 (Region)
open ShellAddress.X86_64 (widened)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s : Cpu} {q : Request}

@[local simp] theorem aux0 : (0 : Fin 15).val = 0 := rfl
@[local simp] theorem aux1 : (1 : Fin 15).val = 1 := rfl
@[local simp] theorem aux2 : (2 : Fin 15).val = 2 := rfl
@[local simp] theorem aux3 : (3 : Fin 15).val = 3 := rfl
@[local simp] theorem aux4 : (4 : Fin 15).val = 4 := rfl
@[local simp] theorem aux5 : (5 : Fin 15).val = 5 := rfl
@[local simp] theorem aux6 : (6 : Fin 15).val = 6 := rfl
@[local simp] theorem aux7 : (7 : Fin 15).val = 7 := rfl
@[local simp] theorem aux8 : (8 : Fin 15).val = 8 := rfl
@[local simp] theorem aux9 : (9 : Fin 15).val = 9 := rfl
@[local simp] theorem aux10 : (10 : Fin 15).val = 10 := rfl
@[local simp] theorem aux11 : (11 : Fin 15).val = 11 := rfl
@[local simp] theorem aux12 : (12 : Fin 15).val = 12 := rfl
@[local simp] theorem aux13 : (13 : Fin 15).val = 13 := rfl
@[local simp] theorem aux14 : (14 : Fin 15).val = 14 := rfl

structure Resume (r : Rights) (b : Val) (s t : Cpu) (q : Request) : Prop where
  run : IdxFind.X86_64.FirstReturn r (b-112) (b+18) (staged b s) (inner b s q) t
  pc : t.rip = b+18
  status : t.regs.rax = 0
  memory : t.mem = result b s q
  stack : t.regs.rsp = frame s+8
  live : t.ms = none
  preserved : IdxFind.X86_64.Preserved s t
  limit : (inner b s q).length ≤ (10*q.count+22)*q.entries.length + 20

theorem invoke (e : Boundary r b s q) : ∃ t, Resume r b s t q := by
  have cb := nested e
  obtain ⟨t,run,limit,status,live,sp,preserved,_,mem⟩ := IdxFind.X86_64.call cb
  have term : IdxFind.X86_64.TerminationClaim := IdxFind.X86_64.equal.termination
  obtain ⟨u,_,_,unique,_⟩ := term _ _ _ _ cb
  have abi : IdxFind.X86_64.ABIClaim := IdxFind.X86_64.equal.abi
  obtain ⟨v,run',_,returned,_⟩ := abi _ _ _ _ cb
  have same := (unique _ _ run).1.trans (unique _ _ run').1.symm
  rw [← same] at returned
  change IdxFind.X86_64.FirstReturn r (b-112) (link (staged b s)) (staged b s) (inner b s q) t at run
  rw [stagedLink] at run
  exact ⟨t,run,returned.trans (stagedLink b s),status,mem,sp,live,preserved,limit⟩

theorem nonoverlap (m : Mem) (a v : Val) (i j : Nat)
    (lim : i ≤ 24) (cap : j ≤ 24) (away : i+8 ≤ j ∨ j+8 ≤ i) :
    (m.writeSize .q (a+BitVec.ofNat 64 i) v).readSize .q (a+BitVec.ofNat 64 j) =
      m.readSize .q (a+BitVec.ofNat 64 j) := by
  apply Mem.readN_congr _ _ _ 8
  intro k hk
  apply IdxFind.X86_64.patchOutside
  rintro ⟨l,hl,eq⟩
  have same : BitVec.ofNat 64 (j+k) = BitVec.ofNat 64 (i+l) := by
    apply (BitVec.add_right_inj a).mp
    simpa only [BitVec.ofNat_add,BitVec.add_assoc] using eq
  have vals := congrArg BitVec.toNat same
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at vals
  omega

theorem savedWords (b : Val) (s : Cpu) :
    (spills b s).readSize .q (frame s+8) = s.regs.rsi ∧
    (spills b s).readSize .q (frame s+16) = s.regs.rdx := by
  have a := fun m v => nonoverlap m (frame s) v 0 8 (by decide) (by decide) (by decide)
  have d := fun m v => nonoverlap m (frame s) v 0 16 (by decide) (by decide) (by decide)
  have f := fun m v => nonoverlap m (frame s) v 16 8 (by decide) (by decide) (by decide)
  simp at a d f
  simp [spills,a,d,f,readStored]

theorem kept (e : Boundary r b s q) (i : Nat) (hi : i ≤ 24) :
    (result b s q).readSize .q (frame s + BitVec.ofNat 64 i) =
      (spills b s).readSize .q (frame s + BitVec.ofNat 64 i) := by
  apply Mem.readN_congr _ _ _ 8
  intro j hj
  apply IdxFind.X86_64.patchOutside
  exact (e.privateStack _ ⟨i+j,by omega,by rw [BitVec.ofNat_add,BitVec.add_assoc]⟩).2.2.2.2.1

end Libp2p.SeenFind.X86_64
