import Requirements.Observed
import Proofs.ObservedX86_64Locality

namespace Libp2p.Observed.X86_64

open X86
open Libp2p.VarintLength.X86_64 (ambient StateEq applyStateWrites)

structure Entry (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base
  code : ImageLoaded base s.mem
  running : s.ms = none
  buffers : BufferEntry s.regs.rdi s.regs.rsi s.regs.rdx
  codeOutside : CodeSeparate base s.regs.rdx
  canBranch : ∀ i : Val, i ∈ ([67, 82, 95, 106, 139] : List Val) → canonical (s.rip + i) = true
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  stack : ∀ i < 8, ∀ j < 32, s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j
  returnOutside : ∀ i (hi : i < offsets.length),
    base + BitVec.ofNat 64 offsets[i] ≠ s.mem.readSize .q s.regs.rsp

def Run (base : Val) (s final : Cpu) : Prop :=
  FetchTrace base (Scope s) (path (ipv6 s) (quic s)) s final

def Output (s final : Cpu) : Prop :=
  final.regs.rax = 0 ∧ (readBytes final.mem s.regs.rdx 32).map BitVec.toNat = referenceOutput s

def ReferenceClaim : Prop := ReferenceBridge ∧
  ∀ base s, Entry base s → ∃ final, Run base s final ∧ Output s final

def ABIClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  final.rip = s.mem.readSize .q s.regs.rsp ∧ final.ms = none ∧
  final.regs.rsp = s.regs.rsp + 8 ∧ savedRegs final.regs = savedRegs s.regs

def MemoryClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  ∀ a, Outside s.regs.rdx 32 a → final.mem.read a = s.mem.read a

def TerminationClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  FirstReturn base (s.mem.readSize .q s.regs.rsp) (path (ipv6 s) (quic s)).length s final ∧
  (path (ipv6 s) (quic s)).length ≤ 37

def ConcurrencyClaim : Prop := ∀ base s, Entry base s →
  ∀ (slots : List Writes), slots.length = (path (ipv6 s) (quic s)).length →
    (∀ w ∈ slots.flatten, Peer base s w.1) →
    ∃ serial final, Run base s serial ∧
      Interleaves base (s.mem.readSize .q s.regs.rsp) (path (ipv6 s) (quic s)) slots s final ∧
      StateEq (applyStateWrites serial slots.flatten) final ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
      final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none ∧ savedRegs final.regs = savedRegs s.regs ∧ Output s final

def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t →
  ipv6 s = ipv6 t → quic s = quic t →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rdx = t.regs.rdx →
  s.regs.rsp = t.regs.rsp → s.mem.readSize .q s.regs.rsp = t.mem.readSize .q t.regs.rsp →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧
    path (ipv6 s) (quic s) = path (ipv6 t) (quic t) ∧
    memoryTrace (path (ipv6 s) (quic s)) s = memoryTrace (path (ipv6 t) (quic t)) t

def DisclosureClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  Output s final ∧ ambient final = ambient s

def timingSafe (inst : Instr) : Bool :=
  match inst.op with
  | .mov .. | .bin .. | .un .. | .shift .. | .jcc .. | .jmp .. | .ret => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧ TerminationClaim

def EffectsClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  ambient final = ambient s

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

end Libp2p.Observed.X86_64
