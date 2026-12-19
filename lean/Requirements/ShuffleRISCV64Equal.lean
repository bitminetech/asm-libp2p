import Models.ShuffleRISCV64Loop
import Models.ShuffleBounds

noncomputable section
namespace Libp2p.Shuffle.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort


def inBounds (q : Layout) : Access → Prop
  | .write p w => Within q ⟨true,p,w.bytes⟩
  | .read p w => Within q ⟨false,p,w.bytes⟩
  | .fetch .. => False


def Covered (b : Word) (d r f : Relocation) (s : CPU) :=
  let q := buffers b d r f s
  ∀ i : Fin 32, ∀ p k : Nat,
    (23 ≤ i.val → i.val < 27 → p < q.count ∧ k < q.count) →
    ∀ a ∈ touches (q.plan p k) i.val, inBounds q a

def Results (post : Word → Relocation → Relocation → Relocation → CPU → Machine → CPU → Machine → Prop) : Prop :=
  ∀ b d r f s m, Entry b d r f s m → ∃ t a, Run b d r f s m t a ∧ post b d r f s m t a

def ReferenceClaim := RandomBlock.ReferenceConformance ∧ Results
  (fun b d r f s _ t _ => t.reg 10 = 0 ∧ Result (buffers b d r f s) s.mem t.mem (buffers b d r f s).count)
def ABIClaim := Results (fun _ _ _ _ s m t a => RandomBelow.RISCV64.ABI s t m a)
def Footprint := Results (fun b d r f s _ t _ => Delta (buffers b d r f s).Writes s.mem t.mem)
def MemoryClaim := Discv5.Baseline.Equal RandomBelow.RISCV64.requirements ∧ Footprint ∧
  (∀ b d r f s m, Entry b d r f s m → Covered b d r f s) ∧
  (∀ b d r f s m u l, Entry b d r f s m → Ready b d r f s u →
    ScalarBoard l → StateAgrees l u → RandomBelow.RISCV64.Entry (draw b d) r f u l)
def TerminationClaim := Results (fun b d r f s m t a =>
  ∀ v c, Run b d r f s m v c → v = t ∧ c = a)

def PublicTraceClaim : Prop :=
  RandomBelow.RISCV64.PublicTraceClaim ∧
  (∀ b d r f s u, Ready b d r f s u →
    RandomBelow.RISCV64.buffers (draw b d) r f u = (buffers b d r f s).inner ∧
    u.reg 1 = b + 40) ∧
  ∀ b d r f s m u l, Entry b d r f s m → Entry b d r f u l →
    SamePlacement (buffers b d r f s) (buffers b d r f u) → s.reg 1 = u.reg 1 →
    Disclosed (buffers b d r f s) (buffers b d r f u) s.mem u.mem →
    (let q := buffers b d r f s
     let q' := buffers b d r f u
     choices (q.key s.mem) (q.counter s.mem) q.count =
       choices (q'.key u.mem) (q'.counter u.mem) q'.count ∧
     (∀ p k j, touches (q.plan p k) j = touches (q'.plan p k) j) ∧
     ∀ t a v c, Run b d r f s m t a → Run b d r f u l v c → t.pc = v.pc)


def timingSafe : Op → Bool
  | .addi .. | .load .double .. | .store .double .. | .load .word .. | .store .word ..
  | .jump .. | .add .. | .slli .. | .ret | .branch .geu .. => true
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
  timing := (∀ d, ∀ i : Fin 32, timingSafe (operation d i.val) = true) ∧ ModeledTiming ∧ PublicTraceClaim
  effects := Footprint ∧ ABIClaim ∧ MemoryClaim


end Libp2p.Shuffle.RISCV64
