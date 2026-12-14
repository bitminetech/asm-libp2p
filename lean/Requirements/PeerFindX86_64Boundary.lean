import Models.PeerFindX86_64Trace

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

open Discv5.Baseline (Region)
open MplexHeader (Disjoint Span)

def frame (s : Cpu) := s.regs.rsp - 152
def bottom (s : Cpu) := innerStack (frame s)
def startSlot (s : Cpu) (table : Nat) := s.regs.rdi + BitVec.ofNat 64 table
def returnPC (s : Cpu) := s.mem.readSize .q s.regs.rsp

/-- Caller-provided initialized state and ordinary, exclusively lent stack and output.
The return word is the last eight bytes of the readable stack. -/
structure Boundary (base : Val) (s : Cpu) (extent table : Nat) (id : PeerID)
    (es : List Entry) : Prop where
  pc : s.rip = base
  live : s.ms = none
  code : Loaded base s.mem
  targets : Targets base
  returnOK : canonical (returnPC s) = true
  returnOutside : ∀ i : Fin offsets.length, returnPC s ≠ base + BitVec.ofNat 64 offsets[i.val]!
  entryAlign : s.regs.rsp.toNat % 16 = 8
  stackRoom : 176 ≤ s.regs.rsp.toNat
  stackEnd : s.regs.rsp.toNat + 8 ≤ 2^64
  stack : StackLayout base (frame s)
  stackCode : TextApart base (bottom s) 184
  imageFit : Region.Valid ⟨base,image.length⟩
  compareFit : Region.Valid ⟨compareAt base,ByteComparison.x86Bytes.length⟩
  leafFit : Region.Valid ⟨innerCode base,ByteEquality.X86_64.image.length⟩
  layout : Geometry s.regs.rdi.toNat extent table es.length
  lengthAlign : s.regs.rdx.toNat % 8 = 0
  lengthFit : Region.Valid ⟨s.regs.rdx,8⟩
  outputAlign : s.regs.rcx.toNat % 8 = 0
  outputFit : Region.Valid ⟨s.regs.rcx,8⟩
  outputCode : TextApart base s.regs.rcx 8
  stackState : Disjoint s.regs.rdi extent (bottom s) 184
  stackQuery : Disjoint s.regs.rsi 48 (bottom s) 184
  stackLength : Disjoint s.regs.rdx 8 (bottom s) 184
  stackOutput : Disjoint (bottom s) 184 s.regs.rcx 8
  outputState : Disjoint s.regs.rdi extent s.regs.rcx 8
  outputQuery : Disjoint s.regs.rsi 48 s.regs.rcx 8
  outputLength : Disjoint s.regs.rdx 8 s.regs.rcx 8
  query : Identifier (frame s) s.regs.rsi id s.mem
  length : s.mem.readSize .q s.regs.rdx = idLength id
  tableHeader : s.mem.readSize .q (s.regs.rdi + 1328) = BitVec.ofNat 64 table
  countHeader : (s.mem.readSize .q (s.regs.rdi + 1336)).toNat = es.length
  records : Records (frame s) (startSlot s table) s.mem es

def Trace (base : Val) (s : Cpu) (table : Nat) (id : PeerID)
    (es : List Entry) (log : List Observation) : Prop :=
  ∃ body, LoopTrace base (frame s) s.regs.rsi id (startSlot s table) es body ∧
    log = (spillEvents base s.regs.rsp ++ headerEvents base s.regs.rdx s.regs.rdi) ++
      body ++ finishEvents base s.regs.rcx (frame s)

def ABI (s t : Cpu) : Prop :=
  t.rip = returnPC s ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
  t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
  VarintLength.X86_64.ambient t = VarintLength.X86_64.ambient s

def ResultOK (s t : Cpu) (table : Nat) (id : PeerID) (es : List Entry) : Prop :=
  t.regs.rax = 0 ∧ t.mem.readSize .q s.regs.rcx = BitVec.ofNat 64 (reference id table es)

def Outside (s t : Cpu) : Prop :=
  ∀ a, ¬ Span (bottom s) 176 a → ¬ Span s.regs.rcx 8 a → t.mem.read a = s.mem.read a

end Libp2p.PeerFind.X86_64
