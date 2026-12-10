import Requirements.Observed
import Proofs.ObservedARM64Locality

namespace Libp2p.Observed.ARM64

open Arm64

structure Entry (base : BitVec 64) (s : State) : Prop where
  pc : s.pc = base
  code : HasImage base s.mem
  running : s.status = .Running
  readable : Readable s
  writable : Writable s
  buffers : BufferEntry (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2)
  returnOutside : ∀ i : Fin image.length, base + offset i ≠ s.readReg64 .lr

def Run (base : BitVec 64) (s final : State) : Prop :=
  FetchTrace base (Scope s) (path (ipv6 s) (quic s)) s final

def Output (s final : State) : Prop :=
  final.readReg64 .x0 = 0 ∧
  (final.mem.readBytes (s.readReg64 .x2) 32).map BitVec.toNat = referenceOutput s

def ReferenceClaim : Prop := ReferenceBridge ∧
  ∀ base s, Entry base s → ∃ final, Run base s final ∧ Output s final

def ABIClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  final.pc = s.readReg64 .lr ∧ final.status = .Running ∧ final.sp = s.sp ∧
  ∀ r, r ∉ clobbered → final.readReg64 r = s.readReg64 r

def MemoryClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  ∀ a, Outside (s.readReg64 .x2) 32 a → final.mem.cells a = s.mem.cells a

def TerminationClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  StepsUntil (program base) (fun state => state.pc = s.readReg64 .lr) s final ∧
  final.pc = s.readReg64 .lr ∧ (path (ipv6 s) (quic s)).length ≤ 32

def ConcurrencyClaim : Prop := ∀ base s, Entry base s →
  ∀ (slots : List Writes), slots.length = (path (ipv6 s) (quic s)).length →
    (∀ w ∈ slots.flatten, Peer base s w.1) →
    ∃ serial final, Run base s serial ∧
      Interleaves base (s.readReg64 .lr) (path (ipv6 s) (quic s)) slots s final ∧
      final = Libp2p.VarintPut.ARM64.applyStateWrites serial slots.flatten ∧
      final.pc = s.readReg64 .lr ∧ final.status = .Running ∧ final.sp = s.sp ∧ Output s final

def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t →
  ipv6 s = ipv6 t → quic s = quic t →
  s.readReg64 .x0 = t.readReg64 .x0 → s.readReg64 .x1 = t.readReg64 .x1 →
  s.readReg64 .x2 = t.readReg64 .x2 → s.readReg64 .lr = t.readReg64 .lr →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧
    path (ipv6 s) (quic s) = path (ipv6 t) (quic t) ∧
    memoryTrace base (path (ipv6 s) (quic s)) s = memoryTrace base (path (ipv6 t) (quic t)) t

def DisclosureClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  Output s final ∧ ambient final = ambient s

def timingSafe : Instr → Bool
  | .ldr .. | .ldp .. | .str .. | .stp .. | .logicalShift .. | .addSubImm ..
  | .bCond .. | .moveWide .. | .b .. | .cbz .. | .bitfield .. | .addSubShift .. | .ret .. => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧ TerminationClaim

def EffectsClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  ambient final = ambient s

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.Observed.ARM64
