import Requirements.HeapFreeX86_64Equal
import Models.MuxEndFrameX86_64Contract

namespace Libp2p.MuxEndFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .mov .q _ _ | .mov .d _ _ | .bin .add .q _ _ | .bin .sub .q _ _ | .call (.rel _)
  | .bin .cmp .q _ _ | .bin .or .q _ _ | .bin .and .q _ _ | .bin .xor .d _ _ | .jcc .e _ | .jmp (.rel _) | .ret => true
  | .jcc .ae _ | .jcc .ne _ | .jcc .b _ | .bin .test .q _ _ => true
  | _ => false

structure Trace where
  before : List Observation
  records : List StreamFree.X86_64.Record
  afterCall : List Observation

def Trace.cost (tr : Trace) : Nat :=
  tr.before.length + (tr.records.map StreamFree.X86_64.Record.cost).sum + tr.afterCall.length

def Traced (r : Rights) (b : Val) (s t : Cpu) (q : Request) (tr : Trace) :=
  ∃ u v, Segment r b s (entry b s q) u ∧
    (if matched q then
      tr.before = StreamKill.X86_64.entry (b-4656) u q.kill ∧
      tr.afterCall = StreamKill.X86_64.exitPath (b-4656) u ∧
      StreamKill.X86_64.Traced r (b-4656) u v q.kill tr.records
    else if finish q then
      StreamRemoteFin.X86_64.Run r (b-77168) u v q.fin ∧ tr = ⟨StreamRemoteFin.X86_64.events (b-77168) u q.fin,[],[]⟩
    else u = v ∧ tr = ⟨[],[],[]⟩) ∧
    Segment r b v (resume b q ++ exitPath b s) t

def PublicTraceClaim : Prop := ∀ r b s t q,
  Boundary r b s q → Boundary r b t q →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rsp = t.regs.rsp → s.regs.rdx = t.regs.rdx →
  ∃ x y records, Run r b s x q ∧ Run r b t y q ∧
    entry b s q = entry b t q ∧ exitPath b s = exitPath b t ∧
    Traced r b s x q records ∧ Traced r b t y q records

def Results (post : Rights → Val → Cpu → Cpu → Request → Prop) : Prop :=
  ∀ r b s q, Boundary r b s q →
    ∃ t, Run r b s t q ∧ post r b s t q

def ReferenceClaim : Prop :=
  Results (fun _r b s t q => t.regs.rax = 0#64 ∧ Outcome q ∧ t.mem = result b s q)
def ABIClaim : Prop :=
  Results (fun _r _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _r _b s t q => Footprint s t q ∧
    Discv5.Baseline.Equal StreamKill.X86_64.requirements ∧ Discv5.Baseline.Equal StreamRemoteFin.X86_64.requirements)
def TerminationClaim : Prop :=
  Results (fun r b s t q => (∀ u, Run r b s u q → u = t) ∧
    ∃ records, Traced r b s t q records ∧
      (entry b s q).length + records.cost + (resume b q).length + (exitPath b s).length ≤
        2100 + 942*q.kill.reset.nodes.length)
def DisclosureClaim : Prop :=
  Results (fun _r b s t q => t.regs.rax = 0#64 ∧ t.mem = result b s q)
def EffectsClaim : Prop :=
  Results (fun _r b s t q => Preserved s t ∧ t.mem = result b s q)

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧ StreamKill.X86_64.requirements.timing ∧ StreamRemoteFin.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.MuxEndFrame.X86_64
