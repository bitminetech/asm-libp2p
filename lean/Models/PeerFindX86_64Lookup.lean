import Models.PeerFindX86_64Layout

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

open MplexHeader (Disjoint)
open ByteEquality.X86_64 (snapshot)

def lengthWord (len : Nat) := BitVec.ofNat 64 len

structure CallInfo (base sp left right : Val) (x y : Nat) (s : Cpu) : Prop where
  entry : ByteComparison.X86_64.Entry (compareAt base) s
  job : s.regs.rdi = jobPtr sp
  lhs : s.regs.rsi = left
  rhs : s.regs.rdx = right
  output : s.regs.rcx = resultPtr sp
  stack : s.regs.rsp = sp - 8
  data : ByteEquality.X86_64.descriptor s = ⟨48,0,48,0,lengthWord x⟩
  other : ByteComparison.X86_64.rightLength s = lengthWord y

def InnerTrace (base sp left right : Val) (x y : Nat) (es : List Observation) : Prop :=
  ∃ s, CallInfo base sp left right x y s ∧ es = ByteComparison.X86_64.trace (compareAt base) s

structure Identifier (sp p : Val) (id : PeerID) (m : Mem) : Prop where
  layout : IDLayout sp p
  data : snapshot m ⟨p, 48⟩ = id.bytes

structure Record (sp row : Val) (e : Entry) (m : Mem) : Prop where
  occupies : m.readSize .d (row + 4) = e.occupancy.zeroExtend 64
  identifier : e.occupancy ≠ 0#32 →
    m.readSize .q (row + 16) = lengthWord e.id.length ∧ Identifier sp (row + 24) e.id m
  flagApart : Disjoint (row + 4) 4 (innerStack sp) 128
  lengthApart : Disjoint (row + 16) 8 (innerStack sp) 128

def Records (sp row : Val) (m : Mem) : List Entry → Prop
  | [] => True
  | e :: es => Record sp row e m ∧ Records sp (row + 184) m es

end Libp2p.PeerFind.X86_64
