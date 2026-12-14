import Requirements.KeepOutboundX86_64Access
import Proofs.Baseline

namespace Libp2p.KeepOutbound.X86_64
open X86
open Reference.KeepOutbound
open ListOutbound.X86_64 (Span)
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

open VarintLength.X86_64 (ambient applyStateWrites StateEq)
abbrev PeerWrite := Val × BitVec 8

def PeerSafe (event : Event) (a : Val) : Prop :=
  ∀ w p n, (w, p, n) ∈ event.2 → ¬ Span p n a

def CodeSafe (base a : Val) : Prop :=
  ¬ Span base image.length a ∧ ¬ Span (outboundBase base) ListOutbound.X86_64.image.length a

inductive Interleaves (base : Val) : Cpu → List Event → List (List PeerWrite) → Cpu → Prop where
  | done (s : Cpu) (tail : List PeerWrite) : Interleaves base s [] [tail] (applyStateWrites s tail)
  | cpu {s after final : Cpu} {e : Event} {trace : List Event}
      {batch : List PeerWrite} {slots : List (List PeerWrite)} :
      Retires base [e] (applyStateWrites s batch) after → Interleaves base after trace slots final →
      Interleaves base s (e :: trace) (batch :: slots) final

def timingSafe (inst : Instr) : Bool :=
  match inst.op with
  | .push .q (.reg _) | .pop .q (.reg _) | .mov .q _ _ | .mov .d _ _
  | .lea .q _ _ | .bin .add .q _ _ | .bin .sub .q _ _ | .bin .xor .d _ _
  | .bin .test .q _ _ | .bin .cmp .q _ _ | .bin .and .q _ _
  | .imulr .q _ _ (some 184) | .un .inc .q _ | .un .dec .q _
  | .cmov .ae .q _ _ | .jcc .ae _ | .jcc .e _ | .jcc .ne _
  | .jmp (.rel _) | .call (.rel _) | .ret => true
  | _ => false

def ReferenceClaim : Prop := ∀ c s, Entry c s →
  ∃ tr t, Retires c.base tr s t ∧ t.regs.rax = 0 ∧
    Contents c t.mem (adjust c.input) ∧ (adjust c.input).Perm c.input.peers

def ABIClaim : Prop := ∀ c s, Entry c s →
  ∃ tr t, Retires c.base tr s t ∧ t.rip = c.stop ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none ∧
    t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
    t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
    t.flags.df = s.flags.df ∧ ambient t = ambient s

def MemoryClaim : Prop := ∀ c s, Entry c s →
  ∃ tr t, Retires c.base tr s t ∧ Safe c tr ∧ Outside c s.mem t.mem

def TerminationClaim : Prop := ∀ c s, Entry c s →
  ∃ tr t, Retires c.base tr s t ∧ t.rip = c.stop ∧
    (∀ ev ∈ tr, ev.1 ≠ c.stop) ∧
    ∀ tr' u, Retires c.base tr' s u → u.rip = c.stop →
      (∀ ev ∈ tr', ev.1 ≠ c.stop) → u = t ∧ tr' = tr

def ConcurrencyClaim : Prop := ∀ c s, Entry c s →
  ∃ tr t, Retires c.base tr s t ∧ Contents c t.mem (adjust c.input) ∧
    ∀ slots : List (List PeerWrite), slots.length = tr.length+1 →
      (∀ w ∈ slots.flatten, canonical w.1 = true ∧ CodeSafe c.base w.1 ∧ ∀ ev ∈ tr, PeerSafe ev w.1) →
      ∃ final, Interleaves c.base s tr slots final ∧ StateEq (applyStateWrites t slots.flatten) final

def PublicTraceClaim : Prop := ∀ c, ∃ tr, ∀ s, Entry c s →
  ∃ t, Retires c.base tr s t ∧ t.rip = c.stop

def DisclosureClaim : Prop := ∀ c s, Entry c s →
  ∃ tr t, Retires c.base tr s t ∧ t.regs.rax = 0 ∧ Contents c t.mem (adjust c.input) ∧
    Outside c s.mem t.mem ∧ ambient t = ambient s

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ListOutbound.X86_64.instructions.all timingSafe = true ∧
  ∀ c s, Entry c s → ∃ tr t, Retires c.base tr s t ∧ t.rip = c.stop ∧
    tr.length ≤ 64 * (c.input.peers.length + prefixSize c.input) + 58

def EffectsClaim : Prop := ∀ c s, Entry c s →
  ∃ tr t, Retires c.base tr s t ∧ t.oracle.bits = s.oracle.bits ∧ ambient t = ambient s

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

end Libp2p.KeepOutbound.X86_64
