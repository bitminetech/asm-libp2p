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

theorem writeKeyRun (e : Boundary c p s) (nz : chunk c.q ≠ 0)
    {a w : Word} {m : Machine} (h : Writing c p s t 32 a w m)
    (d : Delta p c.heap.Contains (allocated c p s) m) (fit : c.payload a) :
    ∃ u, Segment c.base c.caller t (writeKey c a) u ∧
      Writing c p s u 38 (a+1) c.q.length (writeByte p m a ((tag c.q).truncate 8)) := by
  let m32 := t
  obtain ⟨l32,sp,arg,xreg,state,value,limit,mem⟩ := h
  have field : loadWord p m32 (c.input+24) = c.q.field := (pieces e (d.same mem)).1
  have p32 : m32.regs.get? .x11 = some (c.input) := arg
  have ok32 : c.readable (c.input+24) 8 := ⟨rfl,(.inr (.inr rfl))⟩
  let m33 := advanceRegister c.base 32 m32 .x14 (c.q.field)
  obtain ⟨h32,l33⟩ := l32.load (j:=33) (ptr:=c.input) (a:=c.input+24) (word:=c.q.field) e
    (.Regidx 11) (.Regidx 14) 24 .x14 id rfl ok32 (alignRead e ok32) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p32)) field put14 rfl (by decide) rfl
  have r32 : Recorded c (event c.base 32 (some (c.input+24,8))) m32 m33 := by
    apply h32.recorded
    change event c.base 32 ((m32.regs.get? .x11).map (fun x => (x + (24#64),8))) = _
    rw [p32]; rfl
  have v33 : m33.regs.get? .x14 = some (c.q.field) := by
    simp (disch := decide) only [m33,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m32,sp,arg,xreg,state,value,limit]
  have ex33 := execute_slli (prepared c.base 33 m33) _ (.Regidx 14) (.Regidx 14) (c.q.field)
    (reg14 _ _ ((prepare_read (by decide)).trans v33)) (put14 _ _)
  let m34 := advanceRegister c.base 33 m33 .x14 (c.q.field <<< 3)
  obtain ⟨h33,l34⟩ := l33.writeReg (j:=34) e .x14 (c.q.field <<< 3) rfl (by decide) rfl ex33
  have r33 : Recorded c (event c.base 33) m33 m34 := h33.recorded rfl
  have v34 : m34.regs.get? .x14 = some (c.q.field <<< 3) := by
    simp (disch := decide) only [m34,m33,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m32,sp,arg,xreg,state,value,limit]
  have add34 := Observed.RISCV64.execute_addi (prepared c.base 34 m34) _
    (.Regidx 14) (.Regidx 14) (2) (c.q.field <<< 3) (reg14 _ _ ((prepare_read (by decide)).trans v34)) (put14 _ _)
  let m35 := advanceRegister c.base 34 m34 .x14 (tag c.q)
  obtain ⟨h34,l35⟩ := l34.writeReg (j:=35) e .x14 (tag c.q) rfl (by decide) rfl add34
  have r34 : Recorded c (event c.base 34) m34 m35 := h34.recorded rfl
  have ptr35 : m35.regs.get? .x12 = some a := by
    simp (disch := decide) only [m35,m34,m33,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m32,sp,arg,xreg,state,value,limit]
  have src35 : m35.regs.get? .x14 = some (tag c.q) := by
    simp (disch := decide) only [m35,m34,m33,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m32,sp,arg,xreg,state,value,limit]
  let m36 := stored c p 35 m35 a ((tag c.q).truncate 8)
  obtain ⟨h35,l36⟩ := byteWrite e (j:=36) (v:=tag c.q) l35 fit ptr35 (.Regidx 14)
    (reg14 _ _ ((prepare_read (by decide)).trans src35)) rfl rfl nz
  have r35 : Recorded c (event c.base 35 (some (a,1))) m35 m36 := by
    apply h35.recorded
    change event c.base 35 ((m35.regs.get? .x12).map (fun x => (x + 0#64,1))) = _
    rw [ptr35]; simp
  have v36 : m36.regs.get? .x12 = some (a) := by
    simp (disch := decide) only [m36,m35,m34,m33,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m32,sp,arg,xreg,state,value,limit]
  have add36 := Observed.RISCV64.execute_addi (prepared c.base 36 m36) _
    (.Regidx 12) (.Regidx 12) (1) (a) (reg12 _ _ ((prepare_read (by decide)).trans v36)) (put12 _ _)
  let m37 := advanceRegister c.base 36 m36 .x12 (a+1)
  obtain ⟨h36,l37⟩ := l36.writeReg (j:=37) e .x12 (a+1) rfl (by decide) rfl add36
  have r36 : Recorded c (event c.base 36) m36 m37 := h36.recorded rfl
  have mem37 : m37.mem = (writeByte p m a ((tag c.q).truncate 8)).mem :=
    byte_congr (a:=a) (p:=p) (v:=(tag c.q).truncate 8) mem
  have len : loadWord p m37 (c.input+16) = c.q.length :=
    (pieces e ((d.byte (payloadPart e nz fit) ((tag c.q).truncate 8)).same mem37)).2
  have p37 : m37.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m37,m36,m35,m34,m33,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m32,sp,arg,xreg,state,value,limit]
  have ok37 : c.readable (c.input+16) 8 := ⟨rfl,(.inr (.inl rfl))⟩
  let m38 := advanceRegister c.base 37 m37 .x14 (c.q.length)
  obtain ⟨h37,l38⟩ := l37.load (j:=38) (ptr:=c.input) (a:=c.input+16) (word:=c.q.length) e
    (.Regidx 11) (.Regidx 14) 16 .x14 id rfl ok37 (alignRead e ok37) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p37)) len put14 rfl (by decide) rfl
  have r37 : Recorded c (event c.base 37 (some (c.input+16,8))) m37 m38 := by
    apply h37.recorded
    change event c.base 37 ((m37.regs.get? .x11).map (fun x => (x + (16#64),8))) = _
    rw [p37]; rfl
  refine ⟨m38,r32 ( r33 ( r34 ( r35 ( r36 ( r37 ( .done _)))))),⟨l38,?_, ?_, ?_, ?_, ?_, ?_, mem37⟩⟩
  all_goals simp (disch := decide) only [m38,m37,m36,m35,m34,m33,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m32,sp,arg,xreg,state,value,limit]

theorem finishBytesRun (e : Boundary c p s) {a w : Word} {m : Machine}
    (h : Writing c p s t 46 a w m) :
    ∃ u, Segment c.base c.caller t (finishBytes c) u ∧ Ready c p s u 47 (a-c.state) m := by
  let m46 := t
  obtain ⟨l46,sp,arg,xreg,state,value,limit,mem⟩ := h
  have sub := Observed.RISCV64.execute_sub (prepared c.base 46 m46) _
    (.Regidx 13) (.Regidx 12) (.Regidx 12) a c.state
    (reg12 _ _ ((prepare_read (by decide)).trans xreg))
    (reg13 _ _ ((prepare_read (by decide)).trans state)) (put12 _ _)
  let m47 := advanceRegister c.base 46 m46 .x12 (a-c.state)
  obtain ⟨h46,l47⟩ := l46.writeReg (j:=47) e .x12 (a-c.state) rfl (by decide) rfl sub
  have r46 : Recorded c (event c.base 46) m46 m47 := h46.recorded rfl
  refine ⟨m47,r46 ( .done _),⟨l47,?_, ?_, ?_, mem⟩⟩
  all_goals simp (disch := decide) only [m47,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m46,sp,arg,xreg,state,value,limit]

end Libp2p.GSRpc.RISCV64
