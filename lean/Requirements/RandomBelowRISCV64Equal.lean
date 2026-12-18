import Models.RandomBelowRISCV64Entry

noncomputable section
namespace Libp2p.RandomBelow.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

def Run (b : Addr) (d ρ : Relocation) (s : CPU) (m : Machine)
    (u : CPU) (a : Machine) (v : CPU) (c : Machine) (t : CPU) (n : Machine) : Prop :=
  Segment b d (buffers b d ρ s) 0 s m 5 u a ∧
  (∃ h p i l, RandomBlock.RISCV64.Run (draw b d) ρ u a h p i l v c) ∧
  ∃ w g y j, Segment b d (buffers b d ρ s) 5 v c 10 w g ∧
    Rounds b d (buffers b d ρ s) w g 64 y j ∧
    Segment b d (buffers b d ρ s) 20 y j 24 t n

def ABI (s t : CPU) (m n : Machine) : Prop :=
  preserved s t ∧ t.reg 2 = s.reg 2 ∧ t.pc = s.reg 1 ∧ t.reg 1 = s.reg 1 ∧
  SystemRegistersAgree m n ∧ StateAgrees n t

def Correct (b : Addr) (d ρ : Relocation) (s t : CPU) :=
  t.reg 10 = 0 ∧ Agreement (buffers b d ρ s) s.mem t.mem

def inBounds (q : Layout) : Access → Prop
  | .write p w => Within q ⟨true,p,w.bytes⟩
  | .read p w => Within q ⟨false,p,w.bytes⟩
  | .fetch .. => False

def Safe (b : Addr) (d ρ : Relocation) (s u : CPU) (a : Machine) (v : CPU) (c : Machine) :=
  RandomBlock.RISCV64.Entry (draw b d) ρ u a ∧
  (∃ h p i l, RandomBlock.RISCV64.Run (draw b d) ρ u a h p i l v c ∧
    RandomBlock.RISCV64.Safe (draw b d) ρ u h p i l) ∧
  (∀ i : Fin 24, ∀ x ∈ touches (buffers b d ρ s) i.val, inBounds (buffers b d ρ s) x)

def Results (post : Addr → Relocation → Relocation → CPU → Machine → CPU → Machine →
    CPU → Machine → CPU → Machine → Prop) : Prop :=
  ∀ b d ρ s m, Entry b d ρ s m → ∃ u a v c t n, Run b d ρ s m u a v c t n ∧ post b d ρ s m u a v c t n

def ReferenceClaim := RandomBlock.ReferenceConformance ∧ Results (fun b d ρ s _ _ _ _ _ t _ => Correct b d ρ s t)
def ABIClaim := Results (fun _ _ _ s m _ _ _ _ t n => ABI s t m n)
def Footprint := Results (fun b d ρ s _ _ _ _ _ t _ => Frame (buffers b d ρ s) s.mem.read8 t.mem.read8)
def MemoryClaim := Discv5.Baseline.Equal RandomBlock.RISCV64.requirements ∧
  Results (fun b d ρ s _ u a v c _ _ => Safe b d ρ s u a v c) ∧ Footprint
def TerminationClaim := Results (fun b d ρ s m u a v c t n =>
  ∀ x g y j z k, Run b d ρ s m x g y j z k → x = u ∧ g = a ∧ y = v ∧ j = c ∧ z = t ∧ k = n)

def PublicTraceClaim : Prop :=
  ∀ b d ρ s r m l, Entry b d ρ s m → Entry b d ρ r l → SamePlacement (buffers b d ρ s) (buffers b d ρ r) →
    s.reg 1 = r.reg 1 →
    ∀ u a v c t n x g y j z k, Run b d ρ s m u a v c t n → Run b d ρ r l x g y j z k →
    (∀ i : Fin 24, touches (buffers b d ρ s) i.val = touches (buffers b d ρ r) i.val) ∧
    t.pc = z.pc ∧ ∀ h p i l₁ h' p' i' l₂,
      RandomBlock.RISCV64.Run (draw b d) ρ u a h p i l₁ v c →
      RandomBlock.RISCV64.Run (draw b d) ρ x g h' p' i' l₂ y j →
      SamePublicCall h h' (RandomBlock.RISCV64.msg u) (RandomBlock.RISCV64.msg x) ∧
      accessTrace (callCode 40) h = accessTrace (callCode 40) h'

def timingSafe : Op → Bool
  | .addi .. | .load .double .. | .store .double .. | .jump .. | .add .. | .ret
  | .branch .ne .. | .srli .. | .and .. => true
  | _ => false

def siteTiming (d : Relocation) (i : Nat) : Bool :=
  match i with
  | 14 | 17 => match (site d i).instr with
    | .RTYPE (_,_,_,.SLTU) | .RTYPE (_,_,_,.SUB) => true
    | _ => false
  | _ => timingSafe (operation d i)

def requirements : Discv5.Baseline.Requirements where
  image := image linux
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := Footprint ∧ MemoryClaim
  publicTrace := PublicTraceClaim
  disclosure := ReferenceClaim ∧ Footprint ∧ PublicTraceClaim
  timing := (∀ d, ∀ i : Fin 24, siteTiming d i.val = true) ∧ ModeledTiming ∧ PublicTraceClaim
  effects := Footprint ∧ ABIClaim ∧ MemoryClaim


end Libp2p.RandomBelow.RISCV64
