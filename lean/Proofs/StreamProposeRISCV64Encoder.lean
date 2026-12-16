import Proofs.StreamProposeRISCV64Select
noncomputable section
namespace Libp2p.StreamPropose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

open StreamQueue (Bytes Clear)

theorem priorWord (e : Boundary c p s) {a b v : Word} (wa : c.writable a) (wb : c.writable b)
    (ne : a ≠ b) (t : Machine) :
    loadWord p (storeWord p t b v) a = loadWord p t a :=
  (writeFrame e wb t).wordEq (e.stackApart _ wa _ wb ne)

theorem encodedFrame (e : Boundary c p s) : Frame p c.localBytes s (encoded c p s) := by
  unfold encoded
  rw [show c.frame+40+8 = c.frame+48 by bv_omega]
  exact ((pairFrame e).trans (stackFrame e (.inr (.inr (.inr (.inr (.inl rfl))))) _)).trans
    (stackFrame e (.inr (.inr (.inr (.inr (.inr rfl))))) _)

theorem encodedRead (e : Boundary c p s) (eq : t.mem = (encoded c p s).mem) :
    loadWord p t (c.frame+16) = c.state := by
  rw [show loadWord p t = loadWord p (encoded c p s) from GSAlloc.RISCV64.sameRead p eq]
  unfold encoded  pair saved
  rw [show c.frame+40+8 = c.frame+48 by bv_omega]
  rw [priorWord e (a:=c.frame+16) (b:=c.frame+48) (.inr (.inl rfl)) (.inr (.inr (.inr (.inr (.inr rfl))))) (by bv_omega) _]
  rw [priorWord e (a:=c.frame+16) (b:=c.frame+40) (.inr (.inl rfl)) (.inr (.inr (.inr (.inr (.inl rfl))))) (by bv_omega) _]
  rw [priorWord e (a:=c.frame+16) (b:=c.frame+24) (.inr (.inl rfl)) (.inr (.inr (.inl rfl))) (by bv_omega) _]
  exact mapped_saved_word _ _ _ _ (e.contiguous _ (.inr (.inl rfl)))

theorem packedRead (e : Boundary c p s) (eq : t.mem = (packed c p s).mem) :
    loadWord p t (c.frame+8) = c.caller := by
  rw [show loadWord p t = loadWord p (packed c p s) from GSAlloc.RISCV64.sameRead p eq]
  unfold packed encoded pair saved
  rw [show c.frame+40+8 = c.frame+48 by bv_omega]
  rw [priorWord e (a:=c.frame+8) (b:=c.frame+32) (.inl rfl) (.inr (.inr (.inr (.inl rfl)))) (by bv_omega) _]
  rw [priorWord e (a:=c.frame+8) (b:=c.frame+48) (.inl rfl) (.inr (.inr (.inr (.inr (.inr rfl))))) (by bv_omega) _]
  rw [priorWord e (a:=c.frame+8) (b:=c.frame+40) (.inl rfl) (.inr (.inr (.inr (.inr (.inl rfl))))) (by bv_omega) _]
  rw [priorWord e (a:=c.frame+8) (b:=c.frame+24) (.inl rfl) (.inr (.inr (.inl rfl))) (by bv_omega) _]
  rw [priorWord e (a:=c.frame+8) (b:=c.frame+16) (.inl rfl) (.inr (.inl rfl)) (by bv_omega) _]
  exact mapped_saved_word _ _ _ _ (e.contiguous _ (.inl rfl))

theorem applicationRead (e : Boundary c p s) (eq : t.mem = (application c p s).mem) :
    loadWord p t (c.frame+8) = c.caller := by
  rw [show loadWord p t = loadWord p (application c p s) from GSAlloc.RISCV64.sameRead p eq]
  unfold application  pair saved
  rw [priorWord e (a:=c.frame+8) (b:=c.frame+32) (.inl rfl) (.inr (.inr (.inr (.inl rfl)))) (by bv_omega) _]
  rw [priorWord e (a:=c.frame+8) (b:=c.frame+24) (.inl rfl) (.inr (.inr (.inl rfl))) (by bv_omega) _]
  rw [priorWord e (a:=c.frame+8) (b:=c.frame+16) (.inl rfl) (.inr (.inl rfl)) (by bv_omega) _]
  exact mapped_saved_word _ _ _ _ (e.contiguous _ (.inl rfl))

def Encoded (c : Call) (p : Mapping) (s t : Machine) :=
  Live c p s t 12 ∧ t.regs.get? .x2 = some c.frame ∧
  t.mem = (encoded c p s).mem ∧ Frame p c.localBytes s t ∧ loadWord p t (c.frame+16) = c.state

theorem gsKeep (r : Register) (keep : volatile r = false) : GsProposal.RISCV64.volatile r = false := by
  cases r <;> first | rfl | exact False.elim (Bool.noConfusion keep)

theorem encoder (e : Boundary c p s) (side : c.q.proposals = 0)
    (f : Stable p s t) (h : SelectArgs c p s t) :
    ∃ u, GsProposal.RISCV64.Retires c.selector t (selectorTrace c) u ∧ Encoded c p s u ∧ SelectorSafe c := by
  have en := e.select side t h
  obtain ⟨_,_,sp,_,_,_,eq⟩ := h
  have ft : Frame p c.localBytes s t := (pairFrame e).change eq
  obtain ⟨v12,v13⟩ := e.data.2.2.2 side
  have a : GsProposal.RISCV64.v12 p t c.selector = c.q.v12 := (ft.wordEq e.flag12Apart).trans v12
  have b : GsProposal.RISCV64.v13 p t c.selector = c.q.v13 := (ft.wordEq e.flag13Apart).trans v13
  have i : GsProposal.RISCV64.index p t c.selector = word c.q.index := (ft.wordEq e.indexApart).trans e.data.2.2.1
  have selected : GsProposal.RISCV64.selected p t c.selector = c.q.version := by
    rw [GsProposal.RISCV64.selected,a,b,i]; rfl
  obtain ⟨u,run,_,mem,kept⟩ := (show GsProposal.RISCV64.DisclosureClaim from
    GsProposal.RISCV64.equal.disclosure) _ _ _ en
  obtain ⟨v,run',ram,_,safe⟩ := (show GsProposal.RISCV64.MemoryClaim from
    GsProposal.RISCV64.equal.memorySafety) _ _ _ en
  obtain ⟨w,run'',pc,_⟩ := (show GsProposal.RISCV64.ABIClaim from
    GsProposal.RISCV64.equal.abi) _ _ _ en
  unfold GsProposal.RISCV64.Run at run run' run''
  cases (run.deterministic run').1
  cases (run.deterministic run'').1
  have stable : Stable p t u := by
    refine ⟨?_,kept.tags,kept.effects,kept.cycles,kept.choices,ram⟩
    intro r keep
    exact kept.registers r (gsKeep r keep)
  unfold GsProposal.RISCV64.referenceMemory at mem
  rw [selected] at mem run safe
  have out : u.mem = (encoded c p s).mem := by
    rw [mem]
    exact storeEq (p:=p) (a:=c.frame+40+8) (v:=(GsProposal.proposal c.q.version).2)
      (storeEq (a:=c.frame+40) (v:=(GsProposal.proposal c.q.version).1) eq)
  have fr := (encodedFrame e).change out
  exact ⟨u,run,⟨⟨f.trans stable,fr.loaded e (fun _ h => .inl h),pc⟩,
    (kept.registers .x2 rfl).trans sp,out,fr,encodedRead e out⟩,safe⟩
end Libp2p.StreamPropose.RISCV64
