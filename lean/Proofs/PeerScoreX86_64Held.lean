import Proofs.PeerScoreX86_64View
namespace Libp2p.PeerScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y v : Word}
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def savedValue (s : Cpu) : Nat → Word
  | 0 => s.regs.rbx
  | 1 => s.regs.rbp
  | 2 => s.regs.r12
  | 3 => s.regs.r13
  | 4 => s.regs.r14
  | 5 => s.regs.r15
  | _ => 0

def Saved (c : Call) (s : Cpu) (m : Mem) (n : Nat) :=
  ∀ j < n, peek m (c.frame+word (144-8*j)) = savedValue s j

abbrev Slots (c : Call) (s : Cpu) (m : Mem) := Saved c s m 6

theorem Call.apartAt (c : Call) {j k : Nat} (h : j < k) (hi : k < 152) :
    c.frame+word k ≠ c.frame+word j := by
  intro bad
  have same : word k = word j := by simpa using bad
  have eq := congrArg BitVec.toNat same
  simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k < 2^64 by omega),
    Nat.mod_eq_of_lt (show j < 2^64 by omega)] at eq
  omega

theorem Slots.writeAt (e : Boundary rights c s) (h : Slots c s m)
    {k : Nat} (hi : k < 104) (al : k % 8 = 0) (v : Word) :
    Slots c s (poke m (c.frame+word k) v) := by
  intro j hj
  rw [savedWord e _ _ _ _ (c.localAt k (by omega) al)
    (c.localAt (144-8*j) (by omega) (by omega)) (Ne.symm (c.apartAt (by omega) (by omega)))]
  exact h j hj

structure Held (c : Call) (s t : Cpu) : Prop where
  live : t.ms = none
  frame : Same c s t.mem
  keep : kept s t
  saved : Slots c s t.mem
  masked : (t.mxcsr >>> 7) &&& 63#32 = 63#32
  rounding : mxcsrRC t.mxcsr = 0

structure At (c : Call) (s t : Cpu) (ip : Word) : Prop extends Held c s t where
  ipAt : t.rip = ip
  stack : t.regs.rsp = c.frame

theorem kept.trans (a : kept s t) (b : kept t u) : kept s u := Eq.trans b a

structure Context (c : Call) (t : Cpu) : Prop where
  state : t.regs.r15 = c.a.state
  peer : t.regs.rbx = c.a.peer
  output : t.regs.r14 = c.a.output

structure Cursor (c : Call) (t : Cpu) (i : Nat) : Prop extends Context c t where
  index : t.regs.rbp = word c.a.index
  topic : t.regs.r12 = word i
  limit : t.regs.r13 = word c.a.q.topicCount

structure Active (c : Call) (t : Cpu) (i : Nat) : Prop extends Cursor c t i where
  params : t.regs.r11 = c.a.params i
  cell : t.regs.r10 = c.a.cell i

def low (t : Cpu) (j : XmmReg) := (t.getXmm j).setWidth 64

end Libp2p.PeerScore.X86_64
