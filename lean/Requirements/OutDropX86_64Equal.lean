import Requirements.OutDropX86_64
import Models.VarintLengthX86_64Trace

namespace Libp2p.OutDrop.X86_64

open X86
open MplexHeader (Span)
open VarintPut.X86_64 (Observation)

def Run (base : Val) (s t : Cpu) : Prop := Retires base (trace base s) s t

def Result (s t : Cpu) : Prop :=
  t.regs.rax = BitVec.ofNat 64 (status (length s) (count s)) ∧
  t.mem.readSize .q (state s) = BitVec.ofNat 64 (remaining (length s) (count s)) ∧
  ∀ i : Fin capacity,
    UInt8.ofBitVec (t.mem.read (state s + 8#64 + BitVec.ofNat 64 i.val)) =
      payload (bytes s) (length s) (count s) i.val

def StateWrite (s : Cpu) (a : Val) : Prop :=
  accepts (length s) (count s) ∧
    (Span (state s) 8 a ∨ Span (state s + 8#64) (length s - count s) a)

def Readable (s : Cpu) (a : Val) : Prop :=
  Span (frame s) 88 a ∨ Span (input s) 8 a ∨ Span (state s) (8 + capacity) a

def Writable (s : Cpu) (a : Val) : Prop :=
  Span (frame s) 80 a ∨ StateWrite s a

def PeerSafe (event : Observation) (peer : Peer) : Prop :=
  ¬ Span event.pc event.width peer.1 ∧ Copy.X86_64.Spares peer event

def ABI (s t : Cpu) : Prop :=
  t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none ∧
  ∀ i ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR), t.regs.get i = s.regs.get i

def ReferenceClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ Result s t ∧
    (accepts (length s) (count s) →
      sequence (fun i => UInt8.ofBitVec (t.mem.read (state s + 8#64 + BitVec.ofNat 64 i)))
          (remaining (length s) (count s)) =
        (sequence (bytes s) (length s)).drop (count s))

def ABIClaim : Prop := ∀ base s, Entry base s → ∃ t, Run base s t ∧ ABI s t

def MemoryClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧
    (∀ event ∈ trace base s, VarintPut.X86_64.Within (Readable s) (Writable s) event) ∧
    (∀ a, ¬ Writable s a → t.mem.read a = s.mem.read a)

def TerminationClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧
    (∀ event ∈ trace base s, event.pc ≠ s.mem.readSize .q s.regs.rsp) ∧
    (∀ other, Run base s other → other = t)

def ConcurrencyClaim : Prop := ∀ base s, Entry base s →
  ∀ slots : List (List Peer),
    slots.length = (trace base s).length + 1 →
    (∀ w ∈ slots.flatten, ¬ Span base image.length w.1 ∧
      ¬ Span (callee base) Copy.X86_64.image.length w.1 ∧
      ∀ event ∈ trace base s, PeerSafe event w) →
    ∃ t, Run base s t ∧ Result s t ∧
      ∃ final, Interleaves base (trace base s) slots s final ∧
        VarintLength.X86_64.StateEq (Copy.X86_64.applyPeers t slots.flatten) final

def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t →
  input s = input t → state s = state t → s.regs.rsp = t.regs.rsp →
  length s = length t → count s = count t →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧ trace base s = trace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ Result s t ∧ ABI s t

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .lea .. | .call (.rel _) => true
  | _ => Copy.X86_64.timingSafe i

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  Copy.X86_64.instructions.all Copy.X86_64.timingSafe = true ∧
  ∀ base s, Entry base s → ∃ t, Run base s t ∧
    (trace base s).length ≤ 65 + 8 * (length s - count s)

def EffectsClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ ABI s t ∧ t.oracle.bits = s.oracle.bits ∧ VarintLength.X86_64.ambient t = VarintLength.X86_64.ambient s ∧
    (∀ a, ¬ Writable s a → t.mem.read a = s.mem.read a)

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.OutDrop.X86_64
