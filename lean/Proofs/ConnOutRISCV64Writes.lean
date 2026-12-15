import Proofs.ConnOutRISCV64Noise

noncomputable section
namespace Libp2p.ConnOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte subrange)
open MsPut.RISCV64 (store writeByte)

def updates (c : Call) (a : Address) := fits c.q ∧
  (AtByte (c.conn+152) 8 a ∨ (c.q.transport = false ∧ AtByte (c.conn+1624) 8 a) ∨
   AtByte (dest c.conn c.q) c.q.message.total a)

def edits (c : Call) (a : Address) := AtByte (c.frameBase+24) 8 a ∨ updates c a
def changed (c : Call) (a : Address) := c.wholeFrame.Contains a ∨ updates c a

theorem inside (e : Boundary c p s) {a : Address} (h : updates c a) : c.state.Contains a := by
  have ha : AtByte c.conn 1680 a := by
    obtain ⟨f,x|⟨_,x⟩|x⟩ := h
    · exact subrange 152 (by decide) x
    · exact subrange 1624 (by decide) x
    · exact destWithin _ e.valid f x
  obtain ⟨i,rfl⟩ := ha
  exact region_contains_offset _ e.connValid _ i.isLt

theorem area (e : Boundary c p s) (a : Address) (h : edits c a) : changed c a := by
  rcases h with ⟨j,rfl⟩|x
  · exact .inl (frameWord e 24 (by decide) j.val j.isLt)
  exact .inr x

theorem owned (e : Boundary c p s) (a : Address) (h : changed c a) : c.owned a := h.imp id (inside e)

theorem allEdits (e : Boundary c p s) (h : Delta p (edits c) (stage c p s) t) : Delta p (changed c) s t :=
  ((Delta.refl _ _ _).chain (stagedDelta e) (fun _ => Or.inl)).chain h (area e)

theorem altered (e : Boundary c p s) : Delta p (edits c) (stage c p s) (booked c p s) := by
  have z := Delta.refl p (edits c) (stage c p s)
  unfold booked book
  by_cases f : fits c.q
  · rw [reserved e.valid f]
    dsimp only
    apply Delta.word e _ (.inr (.inr (.inr (.inr (.inr rfl))))) (fun j hj => .inl (atAddr _ hj))
    have first := Delta.word e z (a := c.conn+152) (.inr (.inr (.inr (.inl rfl))))
      (fun j hj => .inr ⟨f,.inl (atAddr _ hj)⟩)
    split
    · apply first
    rename_i h
    exact Delta.word e (first _) (.inr (.inr (.inr (.inr (.inl rfl)))))
      (fun j hj => .inr ⟨f,.inr (.inl ⟨Bool.eq_false_iff.mpr h,atAddr _ hj⟩)⟩) _
  rw [rejected e.valid f]
  exact z

theorem unchanged (e : Boundary c p s) (h : Delta p (edits c) (stage c p s) t)
    (k : Nat) (fit : k < 176) (away : k < 24 ∨ 32 ≤ k) :
    (p.view t).byteAt (address c.frameBase k) = (p.view (stage c p s)).byteAt (address c.frameBase k) := by
  refine Delta.inside e h (fun a ha => owned e a (area e a ha)) (.inl (frameAt e _ fit)) ?_
  rintro (x|x)
  · exact addrApart (k := 24) (n := 8) (by decide) (by omega) (by omega) x
  · exact e.privateStack _ (frameAt e k fit) _ (inside e x) rfl

theorem unchangedWord (e : Boundary c p s) (h : Delta p (edits c) (stage c p s) t)
    (k : Nat) (fit : k+8 ≤ 176) (away : k+8 ≤ 24 ∨ 32 ≤ k) :
    mappedBytes (p.view t) (address c.frameBase k) 8 =
      mappedBytes (p.view (stage c p s)) (address c.frameBase k) 8 := by
  apply mapped_equal
  intro i hi
  change (p.view t).byteAt (address (address c.frameBase k) i) =
    (p.view (stage c p s)).byteAt (address (address c.frameBase k) i)
  rw [addr_add]
  exact unchanged e h _ (by omega) (by omega)

theorem fromStage (e : Boundary c p s) (h : Delta p (edits c) (stage c p s) t)
    (i : Nat) (hi : i < c.q.message.total) :
    (p.view t).byteAt (address (c.frameBase+40) i) = payload c.q i := by
  have bound := (size e.valid).2
  have shift : address (c.frameBase+40) i = address c.buf (8 + i) := by
    simp [Call.buf,address,BitVec.ofNat_add,BitVec.add_assoc]; bv_omega
  refine Eq.trans ?_ ((congrArg (p.view (stage c p s)).byteAt shift).trans ((stagedWire e).2 i hi))
  change (p.view t).byteAt (address (address c.frameBase 40) i) =
    (p.view (stage c p s)).byteAt (address (address c.frameBase 40) i)
  rw [addr_add]
  exact unchanged e h _ (by omega) (by omega)

theorem offsetWord (e : Boundary c p s) (f : fits c.q) :
    mappedBytes (p.view (booked c p s)) (c.frameBase+24) 8 = BitVec.ofNat 64 c.q.used := by
  rw [booked,book,reserved e.valid f]
  exact mapped_saved_word p _ _ _ (e.contiguous _ (.inr (.inr (.inr (.inr (.inr rfl))))))

end Libp2p.ConnOut.RISCV64
