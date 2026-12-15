import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
import Proofs.IdxDelX86_64Memory
namespace Libp2p.IdxDel.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


@[simp] theorem sizeAt0 : (instructions[0]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt1 : (instructions[1]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt2 : (instructions[2]?.getD default).len = 5 := rfl
@[simp] theorem sizeAt3 : (instructions[3]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt4 : (instructions[4]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt5 : (instructions[5]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt6 : (instructions[6]?.getD default).len = 10 := rfl
@[simp] theorem sizeAt7 : (instructions[7]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt8 : (instructions[8]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt9 : (instructions[9]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt10 : (instructions[10]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt11 : (instructions[11]?.getD default).len = 10 := rfl
@[simp] theorem sizeAt12 : (instructions[12]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt13 : (instructions[13]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt14 : (instructions[14]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt15 : (instructions[15]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt16 : (instructions[16]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt17 : (instructions[17]?.getD default).len = 6 := rfl
@[simp] theorem sizeAt18 : (instructions[18]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt19 : (instructions[19]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt20 : (instructions[20]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt21 : (instructions[21]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt22 : (instructions[22]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt23 : (instructions[23]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt24 : (instructions[24]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt25 : (instructions[25]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt26 : (instructions[26]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt27 : (instructions[27]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt28 : (instructions[28]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt29 : (instructions[29]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt30 : (instructions[30]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt31 : (instructions[31]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt32 : (instructions[32]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt33 : (instructions[33]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt34 : (instructions[34]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt35 : (instructions[35]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt36 : (instructions[36]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt37 : (instructions[37]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt38 : (instructions[38]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt39 : (instructions[39]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt40 : (instructions[40]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt41 : (instructions[41]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt42 : (instructions[42]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt43 : (instructions[43]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt44 : (instructions[44]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt45 : (instructions[45]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt46 : (instructions[46]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt47 : (instructions[47]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt48 : (instructions[48]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt49 : (instructions[49]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt50 : (instructions[50]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt51 : (instructions[51]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt52 : (instructions[52]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt53 : (instructions[53]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt54 : (instructions[54]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt55 : (instructions[55]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt56 : (instructions[56]?.getD default).len = 4 := rfl
@[simp] theorem sizeAt57 : (instructions[57]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt58 : (instructions[58]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt59 : (instructions[59]?.getD default).len = 3 := rfl
@[simp] theorem sizeAt60 : (instructions[60]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt61 : (instructions[61]?.getD default).len = 8 := rfl
@[simp] theorem sizeAt62 : (instructions[62]?.getD default).len = 2 := rfl
@[simp] theorem sizeAt63 : (instructions[63]?.getD default).len = 1 := rfl

theorem neFlag (f : Flags) (a b : Val) :
    Cc.eval .ne (Flags.sub .q a b f) = !(decide (a = b)) := by
  change (!Cc.eval .e _) = _
  rw [OnStreamClose.X86_64.eqFlag]

theorem zeroFlag (f : Flags) (a : Val) (v : Bool) :
    Cc.eval .e (Flags.logic .q a v f) = decide (a = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,ShellSize.X86_64.trunc_quad]


theorem headerKept (e : Boundary r b s q) (st : Stable (owned s q) s.mem n) (j : Nat) (hj : j < 3) :
    n.readSize .q (s.regs.rsi+word (j*8)) = s.mem.readSize .q (s.regs.rsi+word (j*8)) := by
  apply st.read
  rintro _ ⟨k,hk,rfl⟩ hit
  apply (e.separate _ hit).2.2.1
  exact ⟨j*8+k,by omega, by rw [word,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem slotsAt (e : Boundary r b s q) (st : Stable (owned s q) s.mem n) :
    n.readSize .q s.regs.rsi = word q.slots := by
  simpa [word] using (headerKept e st 0 (by decide)).trans (by simpa [word] using e.data.1 :
    s.mem.readSize .q (s.regs.rsi+word (0*8)) = word q.slots)

def Frame (pc : Word) (s : Cpu) (_q : Request) (h j : Word) (t : Cpu) :=
  t.rip = pc ∧ t.ms = none ∧ Kept s t ∧ t.regs.rdi = s.regs.rdi ∧
  t.regs.rsi = s.regs.rsi ∧ t.regs.rdx = s.regs.rdx ∧ t.regs.rsp = s.regs.rsp ∧
  t.regs.r8 = h ∧ t.regs.rcx = j

def HashStart (s : Cpu) (q : Request) (h j : Word) (x : Entry) (t : Cpu) (b : Word) :=
  Frame (b+7) s q h j t ∧ t.regs.r9 = word x.index

def Mixing (s : Cpu) (q : Request) (h j : Word) (_x : Entry)
    (p acc : Word) (n : Nat) (t : Cpu) (b : Word) :=
  Frame (b+32) s q h j t ∧ t.regs.r9 = p ∧
  t.regs.r10 = word n ∧ t.regs.rax = acc

def Reducing (s : Cpu) (q : Request) (h j : Word) (_x : Entry)
    (acc : Word) (r n : Nat) (t : Cpu) (b : Word) :=
  Frame (if n = 0 then (b+104) else (b+75)) s q h j t ∧
  t.regs.r9 = word r ∧ t.regs.r10 = word n ∧
  t.regs.rax = acc

end Libp2p.IdxDel.X86_64
