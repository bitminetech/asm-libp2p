import Models.ShuffleX86_64Loop
import Models.ShuffleBounds

namespace Libp2p.Shuffle.X86_64
open X86 Crypto.X86_64



def Covered (b : Word) (d r f : Relocation) (s : Cpu) :=
  let q := buffers b d r f s
  ∀ i : Fin 25, ∀ p k : Nat,
    (17 ≤ i.val → i.val < 21 → p < q.count ∧ k < q.count) →
    ∀ a ∈ touches (q.plan p k) i.val, Within q a

def Results (post : Word → Relocation → Relocation → Relocation → Cpu → Cpu → Prop) : Prop :=
  ∀ b d r f s, Entry b d r f s → ∃ t, Run b d r f s t ∧ post b d r f s t

def ReferenceClaim := RandomBlock.ReferenceConformance ∧ Results
  (fun b d r f s t => t.regs.rax = 0 ∧ Result (buffers b d r f s) (byteView s.mem) (byteView t.mem) (buffers b d r f s).count)
def ABIClaim := Results (fun _ _ _ _ s t => RandomBelow.X86_64.ABI s t)
def Footprint := Results (fun b d r f s t => Delta (buffers b d r f s).Writes (byteView s.mem) (byteView t.mem))
def MemoryClaim := Discv5.Baseline.Equal RandomBelow.X86_64.requirements ∧ Footprint ∧
  (∀ b d r f s, Entry b d r f s → Covered b d r f s) ∧
  (∀ b d r f s u, Entry b d r f s → Ready b d r f s u →
    RandomBelow.X86_64.Entry (draw b d) r f u)
def TerminationClaim := Results (fun b d r f s t =>
  ∀ v, Run b d r f s v → v = t)

def PublicTraceClaim : Prop :=
  RandomBelow.X86_64.PublicTraceClaim ∧
  (∀ b d r f s u, Ready b d r f s u →
    RandomBelow.X86_64.buffers (draw b d) r f u = (buffers b d r f s).inner ∧
    returningTo u = b + 57) ∧
  ∀ b d r f s u, Entry b d r f s → Entry b d r f u →
    SamePlacement (buffers b d r f s) (buffers b d r f u) → returningTo s = returningTo u →
    Disclosed (buffers b d r f s) (buffers b d r f u) (byteView s.mem) (byteView u.mem) →
    (let q := buffers b d r f s
     let q' := buffers b d r f u
     choices (q.key (byteView s.mem)) (q.counter (byteView s.mem)) q.count =
       choices (q'.key (byteView u.mem)) (q'.counter (byteView u.mem)) q'.count ∧
     (∀ p k j, touches (q.plan p k) j = touches (q'.plan p k) j) ∧
     ∀ t v, Run b d r f s t → Run b d r f u v → t.rip = v.rip)


def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .mov .q _ _ | .mov .d _ _ | .lea .q .. | .bin .add .q _ _ | .bin .sub .q _ _
  | .bin .cmp .q _ _ | .call (.rel _) | .jmp (.rel _) | .jcc .be .. | .ret => true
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


end Libp2p.Shuffle.X86_64
