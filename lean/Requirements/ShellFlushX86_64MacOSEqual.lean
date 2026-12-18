import Models.ShellFlushX86_64MacOSReport
namespace Libp2p.ShellFlush.X86_64.MacOS
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


open ShellConnEvent (Valid Fits)
open Discv5.Baseline

def Executed (r : Rights) (τ : Word) (b : Word) (s : Cpu) (q : ShellConnEvent.Request) (l : ShellDrop.Lease) (send : Service) :=
  let res := reference q (used s) send
  let out := fun t => Preserved s t ∧ Output τ s q res t ∧ Unchanged τ s q t
  launch r τ b s q l send out (report r b s q l res out)

def Outcomes (extra : Cpu → ShellConnEvent.Request → ShellDrop.Lease → Service → Prop) :=
  ∀ r τ b s q l send, Boundary r τ b s q l → Linked r τ b s q l →
    Permitted 35 (used s) send →
      Executed r τ b s q l send ∧ extra s q l send

def Callees := Equal ShellMove.X86_64.requirements ∧ Equal ShellConnEvent.X86_64.requirements ∧
  Equal ShellDrop.X86_64.MacOS.requirements

def ReferenceClaim := Outcomes (fun s q _ send =>
  (reference q (used s) send).sent = ((plan q (used s) send).map credited).sum)
def ABIClaim := Outcomes (fun s _ _ _ => (frame s).toNat % 16 = 0)
def MemoryClaim := Outcomes (fun s q _ send =>
  ∀ ev ∈ completions q (reference q (used s) send), Valid ev ∧ Fits ev)
def TerminationClaim := Outcomes (fun s q _ send =>
  (plan q (used s) send).length ≤ used s ∧
    (reference q (used s) send).sent ≤ used s ∧ used s ≤ 1073741824)
def EffectsClaim := Outcomes (fun s q l send =>
  let res := reference q (used s) send
  used s ≠ 0 → q.room < 64 → res = ⟨1,0,0⟩ ∧ plan q (used s) send = [] ∧
    finish (fun m => Mem.writeSize m .q) (fun _ _ => s.mem) (context s) (events s) q (used s) res s.mem = s.mem ∧
    completions q res = [] ∧ released l res = [])

/-- Branches and addresses depend on the public lengths, pointers and OS
    replies. No transmitted byte enters the plan or selects a completion. -/
def PublicTraceClaim := Outcomes (fun s q _ send =>
  ∀ t a, used t = used s → ShellConnEvent.Request.room a = q.room →
    plan a (used t) send = plan q (used s) send ∧
    reference a (used t) send = reference q (used s) send)

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .bin .add _ _ _ | .bin .sub _ _ _ | .bin .test _ _ _ | .bin .xor _ _ _
  | .bin .cmp _ _ _ | .mov _ _ _ | .lea _ _ _ | .call (.rel _)
  | .push .q (.reg _) | .pop .q (.reg _) | .movx .sign .q .d .rax (.reg .rax)
  | .un .neg .q (.reg .rax) | .jcc .b _ | .jcc .s _
  | .jcc .ne _ | .jcc .e _ | .jmp (.rel _) | .ret => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim ∧ Callees
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := ReferenceClaim ∧ MemoryClaim
  timing := instructions.all timingSafe = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ShellFlush.X86_64.MacOS
