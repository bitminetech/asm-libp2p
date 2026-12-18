import Models.RandomBelowX86_64Entry
import Models.RandomBelowBounds

namespace Libp2p.RandomBelow.X86_64
open X86
open Crypto.X86_64 (CallerEntry DataWithin callRead callBorrow callEvents returnAt callSteps byteView)

def Run (b : Val) (d ρ : Relocation) (s u v t : Cpu) : Prop :=
  Segment b d (buffers b d ρ s) 0 s 4 u ∧
  (∃ h i, RandomBlock.X86_64.Run (draw b d) ρ u h i v) ∧
  ∃ w y, Segment b d (buffers b d ρ s) 4 v 9 w ∧
    Rounds b d (buffers b d ρ s) w 64 y ∧
    Segment b d (buffers b d ρ s) 19 y 22 t

def ABI (s t : Cpu) : Prop :=
  saved s t ∧ t.rip = returningTo s ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none

def Correct (b : Val) (d ρ : Relocation) (s t : Cpu) :=
  t.regs.rax = 0 ∧ Agreement (buffers b d ρ s) (byteView s.mem) (byteView t.mem)

def Safe (b : Val) (d ρ : Relocation) (s u v : Cpu) :=
  RandomBlock.X86_64.Entry (draw b d) ρ u ∧
  (∃ h i, RandomBlock.X86_64.Run (draw b d) ρ u h i v ∧
    RandomBlock.X86_64.Safe (draw b d) ρ u h i) ∧
  (∀ i : Fin 22, Covered (buffers b d ρ s) (touches (buffers b d ρ s) i.val))

def Results (post : Val → Relocation → Relocation → Cpu → Cpu → Cpu → Cpu → Prop) : Prop :=
  ∀ b d ρ s, Entry b d ρ s → ∃ u v t, Run b d ρ s u v t ∧ post b d ρ s u v t

def ReferenceClaim := RandomBlock.ReferenceConformance ∧ Results (fun b d ρ s _ _ t => Correct b d ρ s t)
def ABIClaim := Results (fun _ _ _ s _ _ t => ABI s t)
def Footprint := Results (fun b d ρ s _ _ t => Frame (buffers b d ρ s) s.mem.read t.mem.read)
def MemoryClaim := Discv5.Baseline.Equal RandomBlock.X86_64.requirements ∧
  Results (fun b d ρ s u v _ => Safe b d ρ s u v) ∧ Footprint
def TerminationClaim := Results (fun b d ρ s u v t =>
  ∀ x y z, Run b d ρ s x y z → x = u ∧ y = v ∧ z = t)

def PublicTraceClaim : Prop :=
  ∀ b d ρ s r, Entry b d ρ s → Entry b d ρ r → SamePlacement (buffers b d ρ s) (buffers b d ρ r) →
    returningTo s = returningTo r →
    ∀ u v t x y z, Run b d ρ s u v t → Run b d ρ r x y z →
    (∀ i : Fin 22, touches (buffers b d ρ s) i.val = touches (buffers b d ρ r) i.val) ∧
    t.rip = z.rip ∧ ∀ h i h' i',
      RandomBlock.X86_64.Run (draw b d) ρ u h i v → RandomBlock.X86_64.Run (draw b d) ρ x h' i' y →
      callEvents (digest b d ρ) h (RandomBlock.X86_64.msg u) =
        callEvents (digest b d ρ) h' (RandomBlock.X86_64.msg x)

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .mov .q _ _ | .bin .add .q _ _ | .bin .sub .q _ _ | .call (.rel _) | .ret
  | .shift .shr .q _ (.imm8 _) | .cmov .ae .q _ (.reg _) | .jcc .ne .. => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := image linux
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := Footprint ∧ MemoryClaim
  publicTrace := PublicTraceClaim
  disclosure := ReferenceClaim ∧ Footprint ∧ PublicTraceClaim
  timing := (∀ d, (instructions d).all timingSafe = true) ∧
    Crypto.X86_64.NativeRequirements.Timing ∧ PublicTraceClaim
  effects := Footprint ∧ ABIClaim ∧ MemoryClaim


end Libp2p.RandomBelow.X86_64
