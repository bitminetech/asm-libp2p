import Models.ScoreDecayX86_64Contract

namespace Libp2p.ScoreDecay.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .mov .q _ _ | .push .q _ | .pop .q _ | .lea .q _ _
  | .bin .add .q _ _ | .bin .sub .q _ _ | .bin .and .q _ _
  | .bin .test .q _ _ | .bin .xor .d _ _
  | .shift .shr .q _ (.imm8 32) | .shift .shl .q _ (.imm8 6)
  | .jcc .e _ | .jmp (.rel _) | .call (.rel _) | .ret => true
  | _ => false

def ControlRead (s : Cpu) (q : Request) (a : Word) :=
  ∃ n x, Meta q n x ∧ a = ptr s+word n

def StackWord (s : Cpu) (a : Word) :=
  a = frame s+16 ∨ a = frame s+8 ∨ a = link s

def Safe (b : Word) (s : Cpu) (q : Request) (e : Edge) :=
  ∀ o ∈ traceAt b (ptr s) (frame s) q e,
    (∀ p n, o.read = some (p,n) → n = 8 ∧ (ControlRead s q p ∨ StackWord s p ∨ p = s.regs.rsp)) ∧
    (∀ p n, o.write = some (p,n) → n = 8 ∧ StackWord s p)

def Bounded (b : Word) (s : Cpu) (q : Request) (e : Edge) :=
  (traceAt b (ptr s) (frame s) q e).length ≤ 16 ∧ (e.work q).length ≤ 1 ∧
  ∀ j ∈ e.work q, Slot q j ∧ ∀ w t u, Child b s e j w t u →
    (Decay.X86_64.callTrace (decayBase b) t).length ≤ 14

def PublicTraceClaim : Prop := ∀ r b s t q v,
  Boundary r b s q v → Boundary r b t q v →
  ptr s = ptr t → frame s = frame t →
  ∃ x y, Run r b s q v x ∧ Run r b t q v y ∧
    ∀ e ∈ route q, traceAt b (ptr s) (frame s) q e = traceAt b (ptr t) (frame t) q e ∧
      ∀ j ∈ e.work q, ∀ w u m f g, Child b s e j w u m → Child b t e j w f g →
        Decay.X86_64.callTrace (decayBase b) u = Decay.X86_64.callTrace (decayBase b) f

def Results (post : Rights → Word → Cpu → Cpu → Request → Store → Prop) : Prop :=
  ∀ r b s q v, Boundary r b s q v → ∃ t, Run r b s q v t ∧ post r b s t q v

def ReferenceClaim := Results (fun _ _ s t q v =>
  t.regs.rax = 0 ∧ Snapshot q (reference (fun (w : Store) n => w n) ScoreDecay.write decay q v)
    (view s t.mem) ∧ Footprint s t q)
def ABIClaim := Results (fun _ _ s t _ _ => Preserved s t)
def MemoryClaim := Results (fun _ b s t q _ => Footprint s t q ∧
  (∀ e ∈ route q, Safe b s q e) ∧ Discv5.Baseline.Equal Decay.X86_64.requirements)
def TerminationClaim := Results (fun r b s t q v =>
  (route q).length ≤ budget q ∧ (∀ e ∈ route q, Bounded b s q e) ∧
  ∀ u, Run r b s q v u → u = t)
def EffectsClaim := Results (fun _ _ s t q _ => Preserved s t ∧ Footprint s t q)

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  disclosure := ReferenceClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  timing := instructions.all timingSafe = true ∧ Decay.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ScoreDecay.X86_64
