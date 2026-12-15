import Proofs.OnStreamResetRISCV64Lookup
import Proofs.OnStreamResetRISCV64Nested
import Proofs.OnStreamResetRISCV64Finish
noncomputable section
namespace Libp2p.OnStreamReset.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open OnStreamClose (inTable hit route header flags kind visible live matchesGeneration app slot record)
open Slot (low32 high32)

theorem restored (e : Boundary c p s) (mem : t.mem = (staged c p s).mem)
    (foot : StreamReset.RISCV64.Footprint c.child p t u) :
    loadWord p u c.frame = c.caller := by
  have step : loadWord p u c.frame = loadWord p (staged c p s) c.frame := by
    apply mapped_equal
    intro i hi
    have away (x : Address) (hx : c.child.owned x) : p.physical (address c.frame i) ≠ p.physical x := by
      have space := e.space
      apply frameApart e hx <;> unfold address word StreamReset.word HeapFree.word Call.frame <;> bv_omega
    change (u.mem[(p.physical (address c.frame i)).toNat]?).getD 0 =
      ((staged c p s).mem[(p.physical (address c.frame i)).toNat]?).getD 0
    rw [foot _ away,mem]
  refine step.trans ((earlier e (saved c p s) (a:=c.slot) (b:=c.frame) (.inr (.inl rfl))
      (frameInside e) (word (slot c.q.row)) ?_).trans (written e s (a:=c.frame) (.inl rfl) c.caller))
  intro i hi j hj
  unfold address word StreamReset.word HeapFree.word Call.slot
  bv_omega

theorem sameSpills (c : Call) (p : Mapping) (eq : t.mem = u.mem) :
    (StreamReset.RISCV64.spills c.child p t).mem = (StreamReset.RISCV64.spills c.child p u).mem := by
  cases t; cases u; dsimp at eq; subst_vars; rfl

theorem verified (e : Boundary c p s) :
    ∃ t, Run c p s t ∧ Stable p s t ∧ t.regs.get? .PC = some c.caller ∧
      t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧
      t.regs.get? .x10 = some 0#64 ∧ t.mem = (result c p s).mem ∧ Footprint c p s t := by
  obtain ⟨x,one,l,sp,ptr,arg,m⟩ := setup e
  obtain ⟨y,two,d⟩ := lookup e l sp ptr arg m
  by_cases h : found c.q
  · obtain ⟨w,three,a,eq⟩ := enter e h d
    have bd := boundary e h a eq
    obtain ⟨v,run,st,pc,sp,_,_,mem,foot⟩ := StreamReset.RISCV64.verified bd
    have all : Footprint c p s v := by
      intro x out
      rw [foot _ (fun _ g => out _ (childOwned g)),eq]
      exact stagedFoot e _ out
    have live : Live c p s v 28 := by
      refine ⟨a.stable.callee st,?_,pc⟩
      intro i hi
      have fit : image.length ≤ executableExtent := by decide +kernel
      have text := region_contains_offset _ e.textValid i (Nat.lt_of_lt_of_le hi fit)
      have same := all (p.physical (c.base+word i)) (fun _ g => e.apart _ g _ (.inl text))
      change (v.mem[(p.physical (c.base+word i)).toNat]?).getD 0 = _
      rw [same]
      exact e.image i hi
    obtain ⟨f,last,st',ret,stack,ra,zero,fm⟩ := finish e live sp (restored e eq foot)
    refine ⟨f,⟨x,y,one,two,?_⟩,st',ret,stack,ra,zero,fm.trans (mem.trans ?_),?_⟩
    · rw [if_pos h];exact ⟨w,v,three,bd,run,last⟩
    · simp only [result,reference,if_neg ((selected_iff e.valid).mpr h)]
      exact StreamReset.RISCV64.sameResult c.child p _ (sameSpills c p eq)
    · intro x hx;rw [fm];exact all x hx
  obtain ⟨sp',m',choice⟩ := d
  rw [if_neg h] at choice
  have link : loadWord p y c.frame = c.caller := by
    rw [sameRead p m']
    exact written e s (a:=c.frame) (.inl rfl) c.caller
  obtain ⟨f,last,st,ret,stack,ra,zero,fm⟩ := finish e choice sp' link
  have z : selected c.q = 0 := Classical.byContradiction (fun n => h ((selected_iff e.valid).mp n))
  refine ⟨f,⟨x,y,one,two,by rw [if_neg h];exact last⟩,st,ret,stack,ra,zero,?_,?_⟩
  · rw [fm,m',result,if_pos z]
  intro a ha;rw [fm,m'];exact saveFoot e a ha

end Libp2p.OnStreamReset.RISCV64
