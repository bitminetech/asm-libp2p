import Proofs.GossipPeerUpRISCV64Ranges
noncomputable section
namespace Libp2p.GossipPeerUp.RISCV64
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

variable {m n : Machine}


theorem stepInspect (e : Boundary c p s) (value : loadWord p (resolveMem c p s) (c.frame+88) = opened c.q) (l51 : Live c p s t 51) (mem : t.mem = (resolveMem c p s).mem)
    (k2 : t.regs.get? .x2 = some (c.frame)) :
    ∃ u, Segment c.base c.caller t (inspectPath c) u ∧ Live c p s u (if opened c.q = 0#64 then 62 else 53) ∧
      u.mem = (resolveMem c p s).mem ∧ u.regs.get? .x2 = some (c.frame) := by
  let m51 := t
  have ptr51 : m51.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  have ok51 : c.readable (c.frame+88) 8 := ⟨rfl,.inl (.inl ⟨88,by decide,by decide,rfl⟩ : c.writable (c.frame+88))⟩
  have read51 : loadWord p m51 (c.frame+88) = opened c.q := by
    rw [show m51 = t from rfl,sameRead p mem]; exact value
  let m52 := advanceRegister c.base 51 m51 .x13 (opened c.q)
  obtain ⟨h51,l52⟩ := l51.load (j:=52) (ptr:=c.frame) (a:=c.frame+88) (word:=opened c.q) e
    (.Regidx 2) (.Regidx 13) 88 .x13 id rfl ok51 (alignRead e ok51) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr51))
    read51 put13 rfl (by decide) rfl
  have r51 : Recorded c (event c.base 51 (some (c.frame+88,8))) m51 m52 := by
    apply h51.recorded
    change event c.base 51 ((m51.regs.get? .x2).map (fun y => (y + (88#64),8))) = _
    rw [ptr51]; rfl
  have bl : m52.regs.get? .x13 = some (opened c.q) := by
    simp (disch := decide) only [m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl
  let m53 := go c.base 52 62 m52 (opened c.q = 0#64)
  obtain ⟨h52,l53⟩ := l52.choose (j:=62) (k:=53) e rfl (opened c.q = 0#64) (branch52 e l52 bl)
  have r52 : Recorded c (event c.base 52) m52 m53 := h52.recorded rfl
  refine ⟨m53,r51 (r52 (.done _)),l53,(go_mem _ _ _ _ _).trans mem,?_⟩
  · simp (disch := decide) only [m53,m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterWipe_other,enterAttempt_other,enterResolve_other,k2,BitVec.add_zero] <;> rfl

end Libp2p.GossipPeerUp.RISCV64
