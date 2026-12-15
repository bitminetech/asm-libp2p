import Proofs.PeerTopicX86_64Memory
import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
namespace Libp2p.PeerTopic.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 65000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


@[simp] theorem sizeAt0 : (instructions[0]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt1 : (instructions[1]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt2 : (instructions[2]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt3 : (instructions[3]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt4 : (instructions[4]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt5 : (instructions[5]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt6 : (instructions[6]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt7 : (instructions[7]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt8 : (instructions[8]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt9 : (instructions[9]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt10 : (instructions[10]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt11 : (instructions[11]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt12 : (instructions[12]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt13 : (instructions[13]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt14 : (instructions[14]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt15 : (instructions[15]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt16 : (instructions[16]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt17 : (instructions[17]?.getD default).len = 6 := rfl
@[simp] theorem sizeAt18 : (instructions[18]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt19 : (instructions[19]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt20 : (instructions[20]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt21 : (instructions[21]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt22 : (instructions[22]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt23 : (instructions[23]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt24 : (instructions[24]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt25 : (instructions[25]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt26 : (instructions[26]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt27 : (instructions[27]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt28 : (instructions[28]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt29 : (instructions[29]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt30 : (instructions[30]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt31 : (instructions[31]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt32 : (instructions[32]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt33 : (instructions[33]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt34 : (instructions[34]?.getD default).len = 1 := rfl
@[simp] theorem sizeAt35 : (instructions[35]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt36 : (instructions[36]?.getD default).len = 1 := rfl

def dyn (back : Val) (t : Cpu) : List (Fin 37) → Cpu
  | [] => t
  | i::is => dyn back (effectWith back i t) is

private theorem staticRoll (t : Cpu) (xs : List (Fin 37)) : roll t xs = dyn backDelta t xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons i is ih => exact ih _

def Inv (b : Word) (s : Cpu) (q : Request) (i : Nat) (t : Cpu) :=
  t.rip = b+99 ∧ t.ms = none ∧ Kept s t ∧ t.regs.rsi = s.regs.rsi+32 ∧
  t.regs.rax = word i ∧ t.regs.rcx = word q.n ∧ t.regs.r9 = dest s.regs.rdi q+40 ∧
  t.regs.rsp = s.regs.rsp

def pre (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b,4,some (s.regs.rsi+16,8),none⟩, ⟨b+4,3,none,none⟩, ⟨b+7,4,none,none⟩, ⟨b+11,4,none,none⟩, ⟨b+15,4,some (s.regs.rdi+8,8),none⟩, ⟨b+19,4,some (s.regs.rdi+16,8),none⟩, ⟨b+23,3,none,none⟩, ⟨b+26,3,some (s.regs.rdi,8),none⟩, ⟨b+29,3,none,none⟩, ⟨b+32,3,none,none⟩, ⟨b+35,2,none,none⟩, ⟨b+37,3,none,none⟩, ⟨b+40,3,some (s.regs.rdx,8),none⟩, ⟨b+43,4,some (s.regs.rdx+8,8),none⟩, ⟨b+47,3,none,none⟩, ⟨b+50,4,none,some (s.regs.rdi+16,8)⟩, ⟨b+54,3,none,some ((dest s.regs.rdi q),8)⟩, ⟨b+57,6,none,none⟩, ⟨b+63,4,none,some ((dest s.regs.rdi q)+8,8)⟩, ⟨b+67,4,none,some ((dest s.regs.rdi q)+16,8)⟩, ⟨b+71,4,none,some ((dest s.regs.rdi q)+24,8)⟩, ⟨b+75,2,none,none⟩, ⟨b+77,5,none,some (tail s.regs.rdi q,8)⟩, ⟨b+82,4,none,some ((dest s.regs.rdi q)+32,8)⟩, ⟨b+86,4,none,none⟩, ⟨b+90,4,none,none⟩, ⟨b+94,5,none,none⟩]

def roundEvents (b : Word) (s : Cpu) (q : Request) (i : Nat) : List Observation :=
  [⟨b+99,3,none,none⟩, ⟨b+102,2,none,none⟩, ⟨b+104,5,some (s.regs.rsi+32+word i,1),none⟩, ⟨b+109,4,none,some (dest s.regs.rdi q+40+word i,1)⟩, ⟨b+113,4,none,none⟩, ⟨b+117,2,none,none⟩]

def doneEvents (b : Word) (s : Cpu) : List Observation :=
  [⟨b+99,3,none,none⟩, ⟨b+102,2,none,none⟩, ⟨b+119,2,none,none⟩, ⟨b+121,1,some (s.regs.rsp,8),none⟩]

private theorem nextState (back : Val) (backEq : 119#64 + back = 99#64) (e : Boundary r b s q) (hf : fits q) {j : Nat} (hj : j < q.n)
    (inv : Inv b s q j t) (st : Stable (owned s q) s.mem t.mem) :
    let xs : List (Fin 37) := [27,28,29,30,31,32]
    Inv b s q (j+1) (dyn back t xs) ∧ (dyn back t xs).mem = Mem.write t.mem (dest s.regs.rdi q+40+word j) (q.payload j) := by
  have inv0 := inv
  have im := loaded e st
  have im1 := loaded e (payloadStable hf st hj)
  have src := sourceByte e st hj
  have grantR := e.source j hj
  have grantW := e.destByte hf j hj
  have neq : word j ≠ word q.n := by
    have bound := e.valid.name
    intro eq
    have a := congrArg BitVec.toNat eq
    simp [word, Nat.mod_eq_of_lt (show j < 2^64 by omega),Nat.mod_eq_of_lt (show q.n < 2^64 by omega)] at a
    omega
  have inc : word j + 1 = word (j+1) := (BitVec.ofNat_add j 1).symm
  obtain ⟨pc,live,kept,srcPtr,idx,len,dstPtr,stack⟩ := inv
  dsimp only
  simp [ret,read,write,BitVec.add_assoc] at im1 src grantR grantW srcPtr idx len dstPtr
  unfold Kept at kept
  have canon : canonical (b+99#64) = true := e.c99
  simp [Inv,roundEvents,Kept,trace,Located,dyn,effect,effectWith,load,store,plus,permits,
    observationAt,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
    OnStreamClose.X86_64.zero,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,
    PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
    (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
    (show Value.trunc .d 19#64 = 19#64 by decide),pc,live,kept,srcPtr,idx,len,dstPtr,im,im1,src,grantR,grantW,neq,inc,stack,canon,backEq]
  all_goals exact inc

theorem one (e : Boundary r b s q) (hf : fits q) {j : Nat} (hj : j < q.n)
    (inv : Inv b s q j t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (roundEvents b s q j) u ∧ Inv b s q (j+1) u ∧
      u.mem = Mem.write t.mem (dest s.regs.rdi q+40+word j) (q.payload j) := by
  have inv0 := inv
  have im := loaded e st
  have im1 := loaded e (payloadStable hf st hj)
  have src := sourceByte e st hj
  have grantR := e.source j hj
  have grantW := e.destByte hf j hj
  have neq : word j ≠ word q.n := by
    have bound := e.valid.name
    intro eq
    have a := congrArg BitVec.toNat eq
    simp [word, Nat.mod_eq_of_lt (show j < 2^64 by omega),Nat.mod_eq_of_lt (show q.n < 2^64 by omega)] at a
    omega
  have inc : word j + 1 = word (j+1) := (BitVec.ofNat_add j 1).symm
  obtain ⟨pc,live,kept,srcPtr,idx,len,dstPtr,stack⟩ := inv
  let xs : List (Fin 37) := [27, 28, 29, 30, 31, 32]
  have check : Located b t xs ∧ trace t xs = roundEvents b s q j := by
    simp [ret,read,write,BitVec.add_assoc] at im1 src grantR grantW srcPtr idx len dstPtr
    unfold Kept at kept
    have canon : canonical (b+99#64) = true := e.c99
    simp [Inv,xs,roundEvents,Kept,trace,Located,dyn,effect,effectWith,load,store,plus,permits,
      observationAt,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      OnStreamClose.X86_64.zero,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 19#64 = 19#64 by decide),pc,live,kept,srcPtr,idx,len,dstPtr,im,im1,src,grantR,grantW,neq,inc,stack,canon,backDelta]

  obtain ⟨loc,tr⟩ := check
  have both : Inv b s q (j+1) (roll t xs) ∧ (roll t xs).mem = Mem.write t.mem (dest s.regs.rdi q+40+word j) (q.payload j) := by
    rw [staticRoll]
    exact nextState backDelta (by decide +kernel) e hf hj inv0 st
  obtain ⟨ready,mem⟩ := both
  have allowed : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [roundEvents,permits]
    exact ⟨e.source j hj,e.destByte hf j hj⟩
  exact ⟨_,tr ▸ loc.run e.code allowed,ready,mem⟩

end Libp2p.PeerTopic.X86_64
