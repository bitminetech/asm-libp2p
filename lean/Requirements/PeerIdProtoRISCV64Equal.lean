import Models.PeerIdProtoRISCV64Trace

noncomputable section
namespace Libp2p.PeerIdProto.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

def msg (s : CPU) := material s.mem (s.reg 10)

def Run (b : Addr) (d : Relocation) (s : CPU) (m : Machine)
    (u : CPU) (a : Machine) (v : CPU) (c : Machine) (t : CPU) (n : Machine) : Prop :=
  (if (msg s).bytes.size ≤ 42 then
    Segment b d (buffers b d s) 0 s m 21 u a ∧ v = u ∧ c = a
   else
    (∃ start j, Segment b d (buffers b d s) 0 s m 5 start j ∧ Segment b d (buffers b d s) 21 start j 28 u a) ∧
    runUntilReturn (sha b d) u (callSteps (msg s).bytes.size) = some v ∧
    (runToReturn (callSteps (msg s).bytes.size)).run a = .ok true c) ∧
  Segment b d (buffers b d s) 28 v c 31 t n

def ABI (s t : CPU) (m n : Machine) : Prop :=
  preserved s t ∧ t.reg 2 = s.reg 2 ∧ t.pc = s.reg 1 ∧ t.reg 1 = s.reg 1 ∧
  SystemRegistersAgree m n ∧ StateAgrees n t

def Correct (b : Addr) (d : Relocation) (s t : CPU) :=
  t.reg 10 = 0 ∧ Agreement (buffers b d s) s.mem t.mem.read8

def inBounds (q : Layout) : Access → Prop
  | .write p w => Within q ⟨true,p,w.bytes⟩
  | .read p w => Within q ⟨false,p,w.bytes⟩
  | .fetch .. => False

def CallSafe (b : Addr) (d : Relocation) (s u : CPU) (a : Machine) (v : CPU) (c : Machine) :=
  SailEntry (sha b d) u a (msg s) 152 ∧ Returned u v a c (msg s) ∧
  PermittedPath (sha b d) u (callCode (msg s).bytes.size) ∧
  (∀ p ∈ accessTrace (callCode (msg s).bytes.size) u, p.isData = true → DataPlacement p) ∧
  (∀ i : Fin 31, ∀ x ∈ touches (buffers b d s) i.val, inBounds (buffers b d s) x)

def Safe (b : Addr) (d : Relocation) (s u : CPU) (a : Machine) (v : CPU) (c : Machine) :=
  if (msg s).bytes.size ≤ 42 then
  (∀ i : Fin 31, ∀ x ∈ touches (buffers b d s) i.val, inBounds (buffers b d s) x)
  else CallSafe b d s u a v c

def Results (post : Addr → Relocation → CPU → Machine → CPU → Machine →
    CPU → Machine → CPU → Machine → Prop) : Prop :=
  ∀ b d s m, Entry b d s m → ∃ u a v c t n, Run b d s m u a v c t n ∧ post b d s m u a v c t n

def ReferenceClaim := ReferenceConformance ∧ Results (fun b d s _ _ _ _ _ t _ => Correct b d s t)
def ABIClaim := Results (fun _ _ s m _ _ _ _ t n => ABI s t m n)
def Footprint := Results (fun b d s _ _ _ _ _ t _ => Frame (buffers b d s) s.mem.read8 t.mem.read8)
def MemoryClaim := Crypto.Baseline.Stateless.Equal modeledRequirements ∧
  Results (fun b d s _ u a v c _ _ => Safe b d s u a v c) ∧ Footprint
def TerminationClaim := Results (fun b d s m u a v c t n =>
  ∀ x g y j z k, Run b d s m x g y j z k → x = u ∧ g = a ∧ y = v ∧ j = c ∧ z = t ∧ k = n)

def PublicTraceClaim : Prop :=
  ∀ b d s r m l, Entry b d s m → Entry b d r l → SamePlacement (buffers b d s) (buffers b d r) →
    (msg s).bytes.size = (msg r).bytes.size →
    s.reg 1 = r.reg 1 →
    ∀ u a v c t n x g y j z k, Run b d s m u a v c t n → Run b d r l x g y j z k →
    (∀ i : Fin 31, touches (buffers b d s) i.val = touches (buffers b d r) i.val) ∧
    ((msg s).bytes.size ≤ 42 ↔ (msg r).bytes.size ≤ 42) ∧
    t.pc = z.pc ∧ (42 < (msg s).bytes.size → SamePublicCall u x (msg s) (msg r) ∧
    accessTrace (callCode (msg s).bytes.size) u = accessTrace (callCode (msg r).bytes.size) x)

def timingSafe : Op → Bool
  | .branch .ltu .. | .slli .. | .addi .. | .load .double .. | .store .double .. | .jump .. | .add .. | .ret => true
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
  timing := (∀ d, ∀ i : Fin 31, timingSafe (operation d i.val) = true) ∧ ModeledTiming ∧ PublicTraceClaim
  effects := Footprint ∧ ABIClaim ∧ MemoryClaim


end Libp2p.PeerIdProto.RISCV64
