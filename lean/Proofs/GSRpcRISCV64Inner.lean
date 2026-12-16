import Proofs.GSRpcRISCV64Held
noncomputable section
namespace Libp2p.GSRpc.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open MsPut.RISCV64 (writeByte byte_congr)

theorem innerLastRun (e : Boundary c p s) (nz : chunk c.q ≠ 0) {a w : Word} {m : Machine}
    (h : Writing c p s t 38 a w m) (fit : c.payload a) (size : w < 128) :
    ∃ u, Segment c.base c.caller t (innerLast c a) u ∧
      Writing c p s u 46 (a+1) w (writeByte p m a (w.truncate 8)) := by
  let m38 := t
  obtain ⟨l38,sp,arg,xreg,state,value,limit,mem⟩ := h
  have ex := branch38 e l38 value limit
  dsimp only at ex
  rw [if_pos size] at ex
  let m44 := redirect c.base 38 44 m38
  obtain ⟨h38,l44⟩ := l38.taken (j:=44) e ex
  have r38 : Recorded c (event c.base 38) m38 m44 := h38.recorded rfl
  have ptr44 : m44.regs.get? .x12 = some a := by
    simp (disch := decide) only [go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m44,m38,sp,arg,xreg,state,value,limit]
  have src44 : m44.regs.get? .x14 = some (w) := by
    simp (disch := decide) only [go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m44,m38,sp,arg,xreg,state,value,limit]
  let m45 := stored c p 44 m44 a ((w).truncate 8)
  obtain ⟨h44,l45⟩ := byteWrite e (j:=45) (v:=w) l44 fit ptr44 (.Regidx 14)
    (reg14 _ _ ((prepare_read (by decide)).trans src44)) rfl rfl nz
  have r44 : Recorded c (event c.base 44 (some (a,1))) m44 m45 := by
    apply h44.recorded
    change event c.base 44 ((m44.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr44]; simp
  have v45 : m45.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m45,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m44,m38,sp,arg,xreg,state,value,limit]
  have add45 := Observed.RISCV64.execute_addi (prepared c.base 45 m45) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v45)) (put12 _ _)
  let m46 := advanceRegister c.base 45 m45 .x12 (a+1)
  obtain ⟨h45,l46⟩ := l45.writeReg (j:=46) e .x12 (a+1) rfl (by decide) rfl add45
  have r45 : Recorded c (event c.base 45) m45 m46 := h45.recorded rfl
  refine ⟨m46,r38 (r44 ( r45 ( .done _))),⟨l46,?_, ?_, ?_, ?_, ?_, ?_, byte_congr (a:=a) (p:=p) (v:=w.truncate 8) mem⟩⟩
  all_goals simp (disch := decide) only [m46,m45,m44,m38,sp,arg,xreg,state,value,limit,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known]

theorem innerMoreRun (e : Boundary c p s) (nz : chunk c.q ≠ 0) {a w : Word} {m : Machine}
    (h : Writing c p s t 38 a w m) (fit : c.payload a) (size : ¬w < 128) :
    ∃ u, Segment c.base c.caller t (innerMore c a) u ∧
      Writing c p s u 38 (a+1) (w >>> 7) (writeByte p m a ((w ||| 128).truncate 8)) := by
  let m38 := t
  obtain ⟨l38,sp,arg,xreg,state,value,limit,mem⟩ := h
  have ex := branch38 e l38 value limit
  dsimp only at ex
  rw [if_neg size] at ex
  let m39 := proceed c.base 38 m38
  obtain ⟨h38,l39⟩ := l38.fall (j:=39) e rfl ex
  have r38 : Recorded c (event c.base 38) m38 m39 := h38.recorded rfl
  have val : m39.regs.get? .x14 = some w := (proceeded _ _ _ _ (by decide) (by decide)).trans value
  have ori := execute_ori (prepared c.base 39 m39) _ (.Regidx 14) (.Regidx 15) 128 w
    (reg14 _ _ ((prepare_read (by decide)).trans val)) (put15 _ _)
  let m40 := advanceRegister c.base 39 m39 .x15 (w ||| 128)
  obtain ⟨h39,l40⟩ := l39.writeReg (j:=40) e .x15 (w ||| 128) rfl (by decide) rfl ori
  have r39 : Recorded c (event c.base 39) m39 m40 := h39.recorded rfl
  have ptr40 : m40.regs.get? .x12 = some a := by
    simp (disch := decide) only [m40,m39,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m38,sp,arg,xreg,state,value,limit]
  have src40 : m40.regs.get? .x15 = some ((w ||| 128)) := by
    simp (disch := decide) only [m40,m39,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m38,sp,arg,xreg,state,value,limit]
  let m41 := stored c p 40 m40 a (((w ||| 128)).truncate 8)
  obtain ⟨h40,l41⟩ := byteWrite e (j:=41) (v:=(w ||| 128)) l40 fit ptr40 (.Regidx 15)
    (reg15 _ _ ((prepare_read (by decide)).trans src40)) rfl rfl nz
  have r40 : Recorded c (event c.base 40 (some (a,1))) m40 m41 := by
    apply h40.recorded
    change event c.base 40 ((m40.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr40]; simp
  have v41 : m41.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m41,m40,m39,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m38,sp,arg,xreg,state,value,limit]
  have add41 := Observed.RISCV64.execute_addi (prepared c.base 41 m41) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v41)) (put12 _ _)
  let m42 := advanceRegister c.base 41 m41 .x12 (a+1)
  obtain ⟨h41,l42⟩ := l41.writeReg (j:=42) e .x12 (a+1) rfl (by decide) rfl add41
  have r41 : Recorded c (event c.base 41) m41 m42 := h41.recorded rfl
  have v42 : m42.regs.get? .x14 = some (w) := by
    simp (disch := decide) only [m42,m41,m40,m39,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m38,sp,arg,xreg,state,value,limit]
  have ex42 := execute_srli (prepared c.base 42 m42) _ (.Regidx 14) (.Regidx 14) (w)
    (reg14 _ _ ((prepare_read (by decide)).trans v42)) (put14 _ _)
  let m43 := advanceRegister c.base 42 m42 .x14 (w >>> 7)
  obtain ⟨h42,l43⟩ := l42.writeReg (j:=43) e .x14 (w >>> 7) rfl (by decide) rfl ex42
  have r42 : Recorded c (event c.base 42) m42 m43 := h42.recorded rfl
  let m44 := redirect c.base 43 38 m43
  obtain ⟨h43,l44⟩ := l43.taken (j:=38) e (branch43 e l43)
  have r43 : Recorded c (event c.base 43) m43 m44 := h43.recorded rfl
  refine ⟨m44,r38 ( r39 ( r40 ( r41 ( r42 ( r43 ( .done _)))))),⟨l44,?_, ?_, ?_, ?_, ?_, ?_, byte_congr (a:=a) (p:=p) (v:=(w ||| 128).truncate 8) mem⟩⟩
  all_goals simp (disch := decide) only [m44,m43,m42,m41,m40,m39,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m38,sp,arg,xreg,state,value,limit]

end Libp2p.GSRpc.RISCV64
