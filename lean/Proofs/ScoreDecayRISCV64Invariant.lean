import Proofs.ScoreDecayRISCV64Branch
noncomputable section
namespace Libp2p.ScoreDecay.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte)
variable {v w : Store} {m n : Machine}


def loc : Spot → Fin 70
  | .outer _ => 14
  | .inner _ _ => 21
  | .first _ _ => 29
  | .mesh _ _ => 33
  | .fail _ _ => 37
  | .invalid _ _ => 41
  | .next _ _ => 45
  | .after _ => 53
  | .advance _ => 57
  | _ => 0

def registers (c : Call) (t : Machine) : Spot → Prop
  | .entry | .done => True
  | .outer i =>
    t.regs.get? .x9 = some (c.state) ∧
    t.regs.get? .x18 = some (c.state+word (peer c.q i)) ∧
    t.regs.get? .x19 = some (word (c.q.peerCount - i)) ∧
    t.regs.get? .x22 = some (c.state+word (row c.q i 0))
  | .inner i j =>
    t.regs.get? .x9 = some (c.state) ∧
    t.regs.get? .x18 = some (c.state+word (peer c.q i)) ∧
    t.regs.get? .x19 = some (word (c.q.peerCount - i)) ∧
    t.regs.get? .x22 = some (c.state+word (row c.q i j)) ∧
    t.regs.get? .x20 = some (c.state+word (topic c.q j)) ∧
    t.regs.get? .x21 = some (word (c.q.topicCount - j))
  | .first i j =>
    t.regs.get? .x9 = some (c.state) ∧
    t.regs.get? .x18 = some (c.state+word (peer c.q i)) ∧
    t.regs.get? .x19 = some (word (c.q.peerCount - i)) ∧
    t.regs.get? .x22 = some (c.state+word (row c.q i j)) ∧
    t.regs.get? .x20 = some (c.state+word (topic c.q j)) ∧
    t.regs.get? .x21 = some (word (c.q.topicCount - j))
  | .mesh i j =>
    t.regs.get? .x9 = some (c.state) ∧
    t.regs.get? .x18 = some (c.state+word (peer c.q i)) ∧
    t.regs.get? .x19 = some (word (c.q.peerCount - i)) ∧
    t.regs.get? .x22 = some (c.state+word (row c.q i j)) ∧
    t.regs.get? .x20 = some (c.state+word (topic c.q j)) ∧
    t.regs.get? .x21 = some (word (c.q.topicCount - j))
  | .fail i j =>
    t.regs.get? .x9 = some (c.state) ∧
    t.regs.get? .x18 = some (c.state+word (peer c.q i)) ∧
    t.regs.get? .x19 = some (word (c.q.peerCount - i)) ∧
    t.regs.get? .x22 = some (c.state+word (row c.q i j)) ∧
    t.regs.get? .x20 = some (c.state+word (topic c.q j)) ∧
    t.regs.get? .x21 = some (word (c.q.topicCount - j))
  | .invalid i j =>
    t.regs.get? .x9 = some (c.state) ∧
    t.regs.get? .x18 = some (c.state+word (peer c.q i)) ∧
    t.regs.get? .x19 = some (word (c.q.peerCount - i)) ∧
    t.regs.get? .x22 = some (c.state+word (row c.q i j)) ∧
    t.regs.get? .x20 = some (c.state+word (topic c.q j)) ∧
    t.regs.get? .x21 = some (word (c.q.topicCount - j))
  | .next i j =>
    t.regs.get? .x9 = some (c.state) ∧
    t.regs.get? .x18 = some (c.state+word (peer c.q i)) ∧
    t.regs.get? .x19 = some (word (c.q.peerCount - i)) ∧
    t.regs.get? .x22 = some (c.state+word (row c.q i j)) ∧
    t.regs.get? .x20 = some (c.state+word (topic c.q j)) ∧
    t.regs.get? .x21 = some (word (c.q.topicCount - j))
  | .after i =>
    t.regs.get? .x9 = some (c.state) ∧
    t.regs.get? .x18 = some (c.state+word (peer c.q i)) ∧
    t.regs.get? .x19 = some (word (c.q.peerCount - i)) ∧
    t.regs.get? .x22 = some (c.state+word (row c.q i c.q.topicCount))
  | .advance i =>
    t.regs.get? .x9 = some (c.state) ∧
    t.regs.get? .x18 = some (c.state+word (peer c.q i)) ∧
    t.regs.get? .x19 = some (word (c.q.peerCount - i)) ∧
    t.regs.get? .x22 = some (c.state+word (row c.q i c.q.topicCount))

structure Backup (c : Call) (p : Mapping) (s t : Machine) : Prop where
  x1 : s.regs.get? .x1 = some (loadWord p t (c.frame))
  x9 : s.regs.get? .x9 = some (loadWord p t (c.frame+8))
  x18 : s.regs.get? .x18 = some (loadWord p t (c.frame+16))
  x19 : s.regs.get? .x19 = some (loadWord p t (c.frame+24))
  x20 : s.regs.get? .x20 = some (loadWord p t (c.frame+32))
  x21 : s.regs.get? .x21 = some (loadWord p t (c.frame+40))
  x22 : s.regs.get? .x22 = some (loadWord p t (c.frame+48))

structure Frame (c : Call) (p : Mapping) (s t : Machine) (v : Store) : Prop where
  stable : Stable p s t
  delta : Delta p c.edits s t
  stack : Backup c p s t
  snap : Snapshot c.q v (view c p t)

def Final (c : Call) (p : Mapping) (s t : Machine) (w : Store) :=
  t.regs.get? .x10 = some 0 ∧ Preserved c p s t ∧ Delta p c.edits s t ∧ Snapshot c.q w (view c p t)

def Inv (c : Call) (p : Mapping) (s : Machine) (z : Spot) (t : Machine) (w : Store) :=
  match z with
  | .entry => s = t ∧ w = c.v
  | .done => Final c p s t w
  | _ => Frame c p s t w ∧ t.regs.get? .PC = some (sitePC c.base (loc z)) ∧
    t.regs.get? .x2 = some c.frame ∧ registers c t z

theorem editsOwned (e : Boundary c p s) : ∀ x, c.edits x → c.owned x := by
  rintro x (h|⟨j,h,j',hj,rfl⟩)
  · exact .inl h
  · exact wordOwned e (.inr ⟨_,e.valid.scores (.counter h),rfl⟩) j' hj

theorem statePart (e : Boundary c p s) {i : Nat} (h : Fits c.q i) {x : Word}
    (b : AtByte (c.state+word i) 8 x) : c.stateMem.Contains x := by
  obtain ⟨⟨j,hj⟩,rfl⟩ := b
  unfold word
  rw [address_offset]
  have := h.2
  exact region_contains_offset _ e.stateValid _ (show i+j < c.q.extent by omega)

theorem Backup.move (b : Backup c p s t)
    (eq : ∀ i, i+8 ≤ 64 → loadWord p u (c.frame+word i) = loadWord p t (c.frame+word i)) :
    Backup c p s u := by
  constructor
  · simpa [word] using (b.x1.trans (congrArg some (show loadWord p t (c.frame) = loadWord p u (c.frame) by simpa [word] using (eq 0 (by decide)).symm)))
  · simpa [word] using (b.x9.trans (congrArg some (show loadWord p t (c.frame+8) = loadWord p u (c.frame+8) by simpa [word] using (eq 8 (by decide)).symm)))
  · simpa [word] using (b.x18.trans (congrArg some (show loadWord p t (c.frame+16) = loadWord p u (c.frame+16) by simpa [word] using (eq 16 (by decide)).symm)))
  · simpa [word] using (b.x19.trans (congrArg some (show loadWord p t (c.frame+24) = loadWord p u (c.frame+24) by simpa [word] using (eq 24 (by decide)).symm)))
  · simpa [word] using (b.x20.trans (congrArg some (show loadWord p t (c.frame+32) = loadWord p u (c.frame+32) by simpa [word] using (eq 32 (by decide)).symm)))
  · simpa [word] using (b.x21.trans (congrArg some (show loadWord p t (c.frame+40) = loadWord p u (c.frame+40) by simpa [word] using (eq 40 (by decide)).symm)))
  · simpa [word] using (b.x22.trans (congrArg some (show loadWord p t (c.frame+48) = loadWord p u (c.frame+48) by simpa [word] using (eq 48 (by decide)).symm)))

theorem Frame.same (f : Frame c p s t v) (h : Stable p s u) (mem : u.mem = t.mem) :
    Frame c p s u v := by
  have change := sameRead p mem
  refine ⟨h,f.delta.same mem,f.stack.move (fun _ _ => by rw [change]),?_⟩
  unfold view
  rw [change]
  exact f.snap

theorem Frame.live (e : Boundary c p s) (f : Frame c p s t v) {i : Fin 70}
    (pc : t.regs.get? .PC = some (sitePC c.base i)) : Live c p s t i :=
  ⟨f.stable,keepImage e f.delta (editsOwned e),pc⟩

end Libp2p.ScoreDecay.RISCV64
