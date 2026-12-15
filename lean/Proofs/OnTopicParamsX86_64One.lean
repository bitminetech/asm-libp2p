import Proofs.OnTopicParamsX86_64Memory
import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
namespace Libp2p.OnTopicParams.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 65000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


@[simp] theorem sizeAt0 : (instructions[0]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt1 : (instructions[1]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt2 : (instructions[2]?.getD default).len = 7 := rfl
@[simp] theorem sizeAt3 : (instructions[3]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt4 : (instructions[4]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt5 : (instructions[5]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt6 : (instructions[6]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt7 : (instructions[7]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt8 : (instructions[8]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt9 : (instructions[9]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt10 : (instructions[10]?.getD default).len = 7 := rfl
@[simp] theorem sizeAt11 : (instructions[11]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt12 : (instructions[12]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt13 : (instructions[13]?.getD default).len = 7 := rfl
@[simp] theorem sizeAt14 : (instructions[14]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt15 : (instructions[15]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt16 : (instructions[16]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt17 : (instructions[17]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt18 : (instructions[18]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt19 : (instructions[19]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt20 : (instructions[20]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt21 : (instructions[21]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt22 : (instructions[22]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt23 : (instructions[23]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt24 : (instructions[24]?.getD default).len = 7 := rfl
@[simp] theorem sizeAt25 : (instructions[25]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt26 : (instructions[26]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt27 : (instructions[27]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt28 : (instructions[28]?.getD default).len = 1 := rfl
@[simp] theorem sizeAt29 : (instructions[29]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt30 : (instructions[30]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt31 : (instructions[31]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt32 : (instructions[32]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt33 : (instructions[33]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt34 : (instructions[34]?.getD default).len = 2 := rfl

def dyn (first back : Val) (t : Cpu) : List (Fin 35) → Cpu
  | [] => t
  | i::is => dyn first back (effectWith first back i t) is

theorem staticRoll (t : Cpu) (xs : List (Fin 35)) : roll t xs = dyn firstBack backDelta t xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons i is ih => exact ih _

theorem neFlag (f : Flags) (a b : Val) :
    Cc.eval .ne (Flags.sub .q a b f) = !(decide (a = b)) := by
  change (!Cc.eval .e _) = _
  rw [OnStreamClose.X86_64.eqFlag]

theorem zeroFlag (f : Flags) (a : Val) (v : Bool) :
    Cc.eval .e (Flags.logic .q a v f) = decide (a = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,ShellSize.X86_64.trunc_quad]

def Frame (pc : Word) (s t : Cpu) (v : Word) :=
  t.rip = pc ∧ t.ms = none ∧ Kept s t ∧ t.regs.rsi = s.regs.rsi ∧
  t.regs.rdx = s.regs.rdx ∧ t.regs.rdi = v ∧ t.regs.rsp = s.regs.rsp

def Cursor (pc : Word) (s : Cpu) (q : Request) (i : Nat) (t : Cpu) :=
  Frame pc s t (word i) ∧ t.regs.r8 = record s.regs.rdi q i ∧
  t.regs.r9 = word q.entries.length ∧ t.mem = s.mem

def Copy (pc : Word) (s : Cpu) (q : Request) (i j : Nat) (t : Cpu) :=
  Frame pc s t (word i) ∧ t.regs.r8 = record s.regs.rdi q i+16 ∧
  t.regs.rcx = displacement j

private theorem stepCopy (back : Val) (backEq : 96#64 + back = 75#64) (e : Boundary r b s q) {i j : Nat}
    (hi : i < q.entries.length) (hj : j < 55)
    (inv : Copy (b+75) s q i j t) (st : Stable (owned s q) s.mem t.mem) :
    let xs : List (Fin 35) := [21, 22, 23, 24, 25]
    Copy (if j+1 = 55 then b+96 else b+75) s q i (j+1) (dyn firstBack back t xs) ∧
      (dyn firstBack back t xs).mem = write t.mem (record s.regs.rdi q i+16+displacement j) (keyWord q j) := by
  have inv0 := inv
  have im := loaded e st
  have im1 := loaded e (payloadStable hi hj st)
  have src := sourceWord e st hj
  have grantR := e.source j hj
  have grantW := e.writes _ ((available hi).2.2 j hj)
  have inc := displacement_next j
  have last := copy_end (i := j+1) (by omega)
  obtain ⟨⟨pc,live,kept,srcPtr,outPtr,idx,stack⟩,dstPtr,off⟩ := inv
  dsimp only
  by_cases endtest : j = 54
  all_goals simp [endtest,ret,read,write,BitVec.add_assoc] at srcPtr outPtr idx stack dstPtr off im im1 src grantR grantW inc last
  all_goals unfold Kept at kept
  all_goals have c75 : canonical (b+75#64) = true := e.branch75
  all_goals simp [Frame,c75,Cursor,Copy,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,dyn,effect,effectWith,effectBy,load,store,plus,permits,
    observationAt,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
    OnStreamClose.X86_64.zero,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,
    PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
    (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
    (show Value.trunc .d 2#64 = 2#64 by decide),pc,live,kept,srcPtr,outPtr,idx,stack,dstPtr,off,im,im1,src,grantR,grantW,inc,last,copyTrace,endtest,e.branch75,backEq]
  all_goals try split <;> simp_all only [↓reduceIte,not_true_eq_false,false_or,true_and,not_false_eq_true]

theorem one (e : Boundary r b s q) {i j : Nat}
    (hi : i < q.entries.length) (hj : j < 55)
    (inv : Copy (b+75) s q i j t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (copyTrace b s.regs.rsi (record s.regs.rdi q i) j) u ∧ Copy (if j+1 = 55 then b+96 else b+75) s q i (j+1) u ∧
      u.mem = write t.mem (record s.regs.rdi q i+16+displacement j) (keyWord q j) := by
  have inv0 := inv
  have im := loaded e st
  have im1 := loaded e (payloadStable hi hj st)
  have src := sourceWord e st hj
  have grantR := e.source j hj
  have grantW := e.writes _ ((available hi).2.2 j hj)
  have inc := displacement_next j
  have last := copy_end (i := j+1) (by omega)
  obtain ⟨⟨pc,live,kept,srcPtr,outPtr,idx,stack⟩,dstPtr,off⟩ := inv
  let xs : List (Fin 35) := [21, 22, 23, 24, 25]
  have check : Located b t xs ∧ trace t xs = copyTrace b s.regs.rsi (record s.regs.rdi q i) j := by
    by_cases endtest : j = 54
    all_goals simp [endtest,ret,read,write,BitVec.add_assoc] at srcPtr outPtr idx stack dstPtr off im im1 src grantR grantW inc last
    all_goals unfold Kept at kept
    all_goals have c75 : canonical (b+75#64) = true := e.branch75
    all_goals simp [Frame,c75,Cursor,Copy,xs,roll,neFlag,zeroFlag,ShellSize.X86_64.multiplied,Kept,trace,Located,dyn,effect,effectWith,effectBy,load,store,plus,permits,
      observationAt,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      OnStreamClose.X86_64.zero,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,
      PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),
      (show Value.trunc .d 2#64 = 2#64 by decide),pc,live,kept,srcPtr,outPtr,idx,stack,dstPtr,off,im,im1,src,grantR,grantW,inc,last,copyTrace,endtest,e.branch75]
    all_goals try split <;> simp_all only [↓reduceIte,not_true_eq_false,false_or,true_and,not_false_eq_true]
  obtain ⟨loc,tr⟩ := check
  have ready : Copy (if j+1 = 55 then b+96 else b+75) s q i (j+1) (roll t xs) ∧
      (roll t xs).mem = write t.mem (record s.regs.rdi q i+16+displacement j) (keyWord q j) := by
    rw [staticRoll]
    exact stepCopy backDelta (by decide +kernel) e hi hj inv0 st
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    simp [copyTrace,permits]
    exact ⟨e.source j hj,e.writes _ ((available hi).2.2 j hj)⟩
  exact ⟨_,tr ▸ loc.run e.code grant,ready⟩

end Libp2p.OnTopicParams.X86_64
