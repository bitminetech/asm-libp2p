import Proofs.PeerScoreRISCV64Progress

noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}

structure Operand (c : Call) (p : Mapping) (t : Machine) (a x : Word) : Prop where
  allowed : c.access a 8
  aligned : a.toNat % 8 = 0
  value : loadWord p t a = x

theorem Operand.later {a x : Word} (h : Operand c p t a x) (pr : Preserves t u) :
    Operand c p u a x := ⟨h.allowed,h.aligned,(pr.load _ _).trans h.value⟩

def setD (f : File) (d : BitVec 5) (v : Word) := Binary64.write f (.Fregidx d) v

def accumulated (a b : Word) := PeerScore.Binary64.add .riscv64 a b
def difference (a b : Word) := PeerScore.Binary64.sub .riscv64 a b
def multiplied (a b : Word) := PeerScore.Binary64.mul .riscv64 a b

theorem Step.next {i j : Fin 166} {addr : Option (Word × Nat)} {g : File}
    (h : Step c p s t f i j addr g) :
    ∃ u, Segment c.base c.caller t f [event c.base i addr] u g ∧ Preserves t u ∧ Live c p s u j := by
  obtain ⟨u,a,b,d⟩ := h
  exact ⟨u,a,d,b⟩

theorem setEq (f : File) (d : BitVec 5) (v : Word) : setD f d v d = v := by
  simp [setD,Binary64.write]

theorem setNe (f : File) (a b : BitVec 5) (v : Word) (h : a ≠ b) : setD f b v a = f a := by
  simp [setD,Binary64.write,h]

end Libp2p.PeerScore.RISCV64
