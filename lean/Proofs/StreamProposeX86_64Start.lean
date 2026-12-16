import Proofs.StreamProposeX86_64Memory
namespace Libp2p.StreamPropose.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}
open StreamQueue (Bytes Clear)
open StreamQueue.X86_64 (self weaken keep wordStable byteStable)

def Fixed (s t : Cpu) := t.ms = none ∧ Kept s t

@[simp] theorem sizeAt0 : (instructions[0]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt1 : (instructions[1]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt2 : (instructions[2]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt3 : (instructions[3]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt4 : (instructions[4]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt5 : (instructions[5]?.getD default).len = 7 := rfl
@[simp] theorem sizeAt6 : (instructions[6]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt7 : (instructions[7]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt8 : (instructions[8]?.getD default).len = 7 := rfl
@[simp] theorem sizeAt9 : (instructions[9]?.getD default).len = 7 := rfl
@[simp] theorem sizeAt10 : (instructions[10]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt11 : (instructions[11]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt12 : (instructions[12]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt13 : (instructions[13]?.getD default).len = 9 := rfl
@[simp] theorem sizeAt14 : (instructions[14]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt15 : (instructions[15]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt16 : (instructions[16]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt17 : (instructions[17]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt18 : (instructions[18]?.getD default).len = 7 := rfl
@[simp] theorem sizeAt19 : (instructions[19]?.getD default).len = 7 := rfl
@[simp] theorem sizeAt20 : (instructions[20]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt21 : (instructions[21]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt22 : (instructions[22]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt23 : (instructions[23]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt24 : (instructions[24]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt25 : (instructions[25]?.getD default).len = 1 := rfl

theorem indexWord (q : Request) :
    word q.index * 136 + word q.proposals = word q.entry := by
  simp only [word,Request.entry,BitVec.ofNat_add,BitVec.ofNat_mul]
  rfl

theorem nonzero (v : Valid q) (h : q.proposals ≠ 0) : word q.proposals ≠ 0 := by
  have := v.list
  intro x
  have := congrArg BitVec.toNat x
  simp [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt v.list] at this
  contradiction

end Libp2p.StreamPropose.X86_64
