import Requirements.QuicEmitRISCV64ABI
import Proofs.QuicEmitRISCV64Bridge
import Proofs.QuicEmitRISCV64Delta
import Proofs.QuicEmitFits
noncomputable section
namespace Libp2p.QuicEmit.RISCV64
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


attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement

open SeenFind (AtByte)
variable {m n : Machine} {rs : List Record} {z : Spot}

def loc : Phase → Fin 178
  | .entry => 0
  | .test => 21
  | .rst => 23
  | .resetRet => 29
  | .dead => 30
  | .syn => 32
  | .openRet => 43
  | .handleRet => 59
  | .send => 62
  | .loop => 63
  | .roomRet _ _ => 84
  | .writeRet _ _ => 100
  | .takeRet _ _ => 125
  | .finish => 130
  | .closeRet => 143
  | .mark => 153
  | .ok => 157
  | .full => 159
  | .out0 => 160
  | .out1 => 160
  | _ => 0

def registers (c : Call) (t : Machine) (z : Spot) : Prop :=
  t.regs.get? .x9 = some c.q.conn ∧ t.regs.get? .x18 = some (c.buffers.stream c.q) ∧
  t.regs.get? .x20 = some c.actions ∧ t.regs.get? .x21 = some z.cursor.flags ∧
  t.regs.get? .x22 = some c.q.wire ∧ t.regs.get? .x25 = some c.state ∧
  match z.phase with
  | .handleRet => t.regs.get? .x19 = some (c.buffers.pos c.q z.cursor)
  | .roomRet h _ => t.regs.get? .x23 = some (available c.q z.cursor h)
  | .writeRet h _ | .takeRet h _ => t.regs.get? .x23 = some (amount c.q z.cursor h)
  | .out0 => t.regs.get? .x5 = some 0
  | .out1 => t.regs.get? .x5 = some 1
  | _ => True

def answer (c : Call) (p : Mapping) (t : Machine) (z : Spot) : Prop :=
  let reserve := fun r : QEvent.Reservation =>
    t.regs.get? .x10 = some (QEvent.status r) ∧
      (r.enough → loadWord p t (c.frame+128) = word r.offset)
  match z.phase with
  | .handleRet => loadWord p t (c.frame+120) = c.q.tag
  | .roomRet _ _ => loadWord p t (c.frame+112) = z.cursor.room
  | .resetRet => t.regs.get? .x10 = some (QReset.status (reset c.q z.cursor))
  | .openRet => reserve (opening z.cursor)
  | .writeRet h _ => reserve (writing c.q z.cursor h)
  | .closeRet => reserve (closing z.cursor)
  | _ => True

structure Backup (c : Call) (p : Mapping) (s t : Machine) : Prop where
  x1 : s.regs.get? .x1 = some (loadWord p t (c.frame))
  x8 : s.regs.get? .x8 = some (loadWord p t (c.frame+8))
  x9 : s.regs.get? .x9 = some (loadWord p t (c.frame+16))
  x18 : s.regs.get? .x18 = some (loadWord p t (c.frame+24))
  x19 : s.regs.get? .x19 = some (loadWord p t (c.frame+32))
  x20 : s.regs.get? .x20 = some (loadWord p t (c.frame+40))
  x21 : s.regs.get? .x21 = some (loadWord p t (c.frame+48))
  x22 : s.regs.get? .x22 = some (loadWord p t (c.frame+56))
  x23 : s.regs.get? .x23 = some (loadWord p t (c.frame+64))
  x24 : s.regs.get? .x24 = some (loadWord p t (c.frame+72))
  x25 : s.regs.get? .x25 = some (loadWord p t (c.frame+80))
  x26 : s.regs.get? .x26 = some (loadWord p t (c.frame+88))
  x27 : s.regs.get? .x27 = some (loadWord p t (c.frame+96))

structure Frame (c : Call) (p : Mapping) (s t : Machine) : Prop where
  stable : Stable p s t
  delta : Delta p c.owned s t
  stack : Backup c p s t

def Final (c : Call) (p : Mapping) (s t : Machine) :=
  t.regs.get? .x10 = some 0 ∧ Preserved c p s t ∧ Delta p c.owned s t

def Inv (c : Call) (p : Mapping) (s : Machine) (rs : List Record) (z : Spot) (t : Machine) :=
  match z.phase with
  | .entry => s = t ∧ rs = [] ∧ z.cursor = c.initial
  | .done0 | .done1 => Final c p s t ∧ Agree p c.scratch (model c p s rs z) t
  | _ => Frame c p s t ∧ Agree p c.scratch (model c p s rs z) t ∧
    t.regs.get? .PC = some (sitePC c.base (loc z.phase)) ∧
    t.regs.get? .x2 = some c.frame ∧ registers c t z ∧ answer c p t z

def Progress (c : Call) (p : Mapping) (s : Machine) :=
  Step c.q c.initial (Inv c p s) (Piece p c.base c.frame c.buffers c.q c.caller)

theorem statePart (e : Boundary c p s) {i : Nat} (h : Fits c.q i) {x : Word}
    (b : AtByte (c.state+word i) 8 x) : c.stateMem.Contains x := by
  obtain ⟨⟨j,hj⟩,rfl⟩ := b
  unfold word
  rw [address_offset]
  have := h.2
  exact region_contains_offset _ e.stateValid _ (show i+j < c.q.extent by omega)


theorem Backup.move (b : Backup c p s t)
    (eq : ∀ i, i+8 ≤ 112 → loadWord p u (c.frame+word i) = loadWord p t (c.frame+word i)) :
    Backup c p s u := by
  constructor
  · simpa [word] using (b.x1.trans (congrArg some (show loadWord p t (c.frame) = loadWord p u (c.frame) by simpa [word] using (eq 0 (by decide)).symm)))
  · simpa [word] using (b.x8.trans (congrArg some (show loadWord p t (c.frame+8) = loadWord p u (c.frame+8) by simpa [word] using (eq 8 (by decide)).symm)))
  · simpa [word] using (b.x9.trans (congrArg some (show loadWord p t (c.frame+16) = loadWord p u (c.frame+16) by simpa [word] using (eq 16 (by decide)).symm)))
  · simpa [word] using (b.x18.trans (congrArg some (show loadWord p t (c.frame+24) = loadWord p u (c.frame+24) by simpa [word] using (eq 24 (by decide)).symm)))
  · simpa [word] using (b.x19.trans (congrArg some (show loadWord p t (c.frame+32) = loadWord p u (c.frame+32) by simpa [word] using (eq 32 (by decide)).symm)))
  · simpa [word] using (b.x20.trans (congrArg some (show loadWord p t (c.frame+40) = loadWord p u (c.frame+40) by simpa [word] using (eq 40 (by decide)).symm)))
  · simpa [word] using (b.x21.trans (congrArg some (show loadWord p t (c.frame+48) = loadWord p u (c.frame+48) by simpa [word] using (eq 48 (by decide)).symm)))
  · simpa [word] using (b.x22.trans (congrArg some (show loadWord p t (c.frame+56) = loadWord p u (c.frame+56) by simpa [word] using (eq 56 (by decide)).symm)))
  · simpa [word] using (b.x23.trans (congrArg some (show loadWord p t (c.frame+64) = loadWord p u (c.frame+64) by simpa [word] using (eq 64 (by decide)).symm)))
  · simpa [word] using (b.x24.trans (congrArg some (show loadWord p t (c.frame+72) = loadWord p u (c.frame+72) by simpa [word] using (eq 72 (by decide)).symm)))
  · simpa [word] using (b.x25.trans (congrArg some (show loadWord p t (c.frame+80) = loadWord p u (c.frame+80) by simpa [word] using (eq 80 (by decide)).symm)))
  · simpa [word] using (b.x26.trans (congrArg some (show loadWord p t (c.frame+88) = loadWord p u (c.frame+88) by simpa [word] using (eq 88 (by decide)).symm)))
  · simpa [word] using (b.x27.trans (congrArg some (show loadWord p t (c.frame+96) = loadWord p u (c.frame+96) by simpa [word] using (eq 96 (by decide)).symm)))

theorem Frame.same (f : Frame c p s t) (h : Stable p s u) (mem : u.mem = t.mem) :
    Frame c p s u :=
  ⟨h,f.delta.same mem,f.stack.move (fun _ _ => by rw [sameRead p mem])⟩

theorem Frame.live (e : Boundary c p s) (f : Frame c p s t) {i : Fin 178}
    (pc : t.regs.get? .PC = some (sitePC c.base i)) : Live c p s t i :=
  ⟨f.stable,keepImage e f.delta (fun _ h => h),pc⟩

theorem scratchOwned (c : Call) : ∀ x, c.scratch x → c.owned x := by
  rintro x (h|h)
  · exact .inl h
  · exact .inr (.inr (.inr h))

theorem restOwned (e : Boundary c p s) : ∀ x, c.rest x → c.owned x := by
  rintro x (⟨i,_,hi,rfl⟩|h)
  · exact .inl (region_contains_offset _ e.frameValid i hi)
  · exact .inr h

theorem childRest (c : Call) : ∀ x, c.working x → c.rest x := by
  rintro x (h|h|h)
  · exact .inl h
  · exact .inr (.inr (.inr h))
  · exact .inr (.inl h)

theorem Frame.more (e : Boundary c p s) (f : Frame c p s t)
    (h : Stable p s u) (d : Delta p c.rest t u) : Frame c p s u := by
  refine ⟨h,f.delta.chain d (restOwned e),f.stack.move ?_⟩
  intro i hi
  apply Delta.read e d (restOwned e) (fun _ hx => .inl (framePart e (by omega) hx))
  intro a hx
  have contains := framePart e (by omega) hx
  rintro (⟨k,hk,hk',eq⟩|h')
  · obtain ⟨⟨j,hj⟩,rfl⟩ := hx
    simp only [address,word,BitVec.add_assoc,BitVec.add_right_inj] at eq
    have := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at this
    omega
  · exact e.reserved _ contains h'

end Libp2p.QuicEmit.RISCV64
