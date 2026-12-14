import Models.IdxAddX86_64Contract
import Proofs.Baseline

namespace Libp2p.IdxAdd.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Region Observation Within)

def output (s : Cpu) (q : Request) (cells : Cells) : Val := slot s.regs.rdi (target q cells)

def expected (s : Cpu) (q : Request) (cells : Cells) : Mem :=
  s.mem.writeSize .d (output s q cells) ((reference q cells (target q cells)).setWidth 64)

def events (b : Val) (s : Cpu) (q : Request) (cells : Cells) : List Observation :=
  publicTrace b s.regs.rdi s.regs.rsi s.regs.rsp q cells

def Run (rights : Rights) (b : Val) (s t : Cpu) (q : Request) (cells : Cells) : Prop :=
  FirstReturn rights b (s.mem.readSize .q s.regs.rsp) s (events b s q cells) t

def readable (s : Cpu) (extent : Nat) (a : Val) : Prop :=
  Region s.regs.rdi extent a ∨ Region s.regs.rsi 24 a ∨ Region s.regs.rsp 8 a

def ReferenceClaim : Prop := ∀ rights b s q cells,
  Boundary rights b s q cells →
  ∃ final, Run rights b s final q cells ∧ final.regs.rax = 0#64 ∧
    final.mem = expected s q cells

def ABIClaim : Prop := ∀ rights b s q cells,
  Boundary rights b s q cells →
  ∃ final, Run rights b s final q cells ∧ final.ms = none ∧
    final.rip = s.mem.readSize .q s.regs.rsp ∧ final.regs.rsp = s.regs.rsp + 8#64 ∧ Preserved s final

def MemoryClaim : Prop := ∀ rights b s q cells,
  Boundary rights b s q cells →
  ∃ final, Run rights b s final q cells ∧
    (∀ a, ¬Region (output s q cells) 4 a → final.mem.read a = s.mem.read a) ∧
    ∀ event ∈ events b s q cells, Within (readable s (q.slots * 4)) (Region (output s q cells) 4) event

def TerminationClaim : Prop := ∀ rights b s q cells,
  Boundary rights b s q cells →
  ∃ final, Run rights b s final q cells ∧
    (events b s q cells).length ≤ 7 * q.slots + 585 ∧
    (∀ trace other, FirstReturn rights b (s.mem.readSize .q s.regs.rsp) s trace other →
      other = final ∧ trace = events b s q cells) ∧
    ∀ event ∈ events b s q cells, event.pc ≠ s.mem.readSize .q s.regs.rsp

def ConcurrencyClaim : Prop := ∀ rights b s q cells,
  Boundary rights b s q cells → ∀ slots : List (List Peer),
  slots.length = (events b s q cells).length + 1 →
  (∀ w ∈ slots.flatten, rights.write w.1 1 ∧ SparesImage b w ∧
      ∀ event ∈ events b s q cells, Spares w event) →
  ∃ final, Scheduled rights b (s.mem.readSize .q s.regs.rsp) slots (events b s q cells) s final ∧
    final.regs.rax = 0#64 ∧ final.ms = none ∧
    ∀ i < 4, let p := output s q cells + BitVec.ofNat 64 i
      final.mem.read p = (expected s q cells).read p

def PublicTraceClaim : Prop := ∀ rights b s t q cells,
  Boundary rights b s q cells → Boundary rights b t q cells →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rsp = t.regs.rsp →
  ∃ sf tf, Run rights b s sf q cells ∧ Run rights b t tf q cells ∧
    events b s q cells = events b t q cells

def DisclosureClaim : Prop := ∀ rights b s q cells,
  Boundary rights b s q cells →
  ∃ final, Run rights b s final q cells ∧ final.regs.rax = 0#64 ∧
    final.mem = expected s q cells

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .mov .q _ _ | .mov .d _ _ | .bin .cmp .q _ _ | .bin .cmp .d _ _
  | .bin .add .q _ _ | .un .inc .q _ | .un .inc .d _ | .un .dec .q _ | .bin .xor .d _ _ | .ret
  | .bin .sub .q _ _ | .lea .q _ _ | .cmov .ae .q _ _ | .shift .shr .q _ (.imm8 _)
  | .jmp (.rel _) | .jcc .e _ | .jcc .ne _ | .jcc .b _ => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ∀ rights b s q cells, Boundary rights b s q cells →
  ∃ final, Run rights b s final q cells ∧
    (events b s q cells).length ≤ 7 * q.slots + 585

def EffectsClaim : Prop := ∀ rights b s q cells,
  Boundary rights b s q cells →
  ∃ final, Run rights b s final q cells ∧ final.ms = none ∧ Preserved s final ∧
    final.mem = expected s q cells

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

end Libp2p.IdxAdd.X86_64
