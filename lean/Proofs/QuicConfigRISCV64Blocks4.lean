import Proofs.QuicConfigRISCV64Finish
import Proofs.ShellSizeRISCV64Steps
noncomputable section
namespace Libp2p.QuicConfig.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem group16 (e : Boundary c p s) (r : Ready c p s t 32 16) :
    ∃ u, Segment c.base c.caller t [event c.base 32 (some (c.state+768,8)),
      event c.base 33,
      event c.base 34,
      event c.base 35,
      event c.base 36 (some (c.dst+128,8))] u ∧ Ready c p s u 37 17 := by
  let t32 := t
  have l32 := r.live
  have v := readStage e 16 (by decide) 768 (by decide) (by decide)
  rw [← sameRead p r.mem] at v
  let t33 := advanceRegister c.base 32 t32 .x13 (c.q 768)
  obtain ⟨h32,l33⟩ := l32.load (j:=33) (ptr:=c.state) (a:=c.state+768) (word:=c.q 768) e
    (.Regidx 10) (.Regidx 13) 768 .x13 id rfl ⟨rfl,.inl ⟨768,by decide,by decide,rfl⟩⟩
    (aligned_offset _ 768 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r.st)) v put13 rfl (by decide) rfl
  have edge32 : Recorded c (event c.base 32 (some (c.state+768,8))) t32 t33 := by
    apply h32.recorded
    change event c.base 32 ((t32.regs.get? .x10).map (fun x => (x + 768#64,8))) = _
    rw [r.st]
    rfl
  let m33 := prepared c.base 33 t33
  have ex33 := Observed.RISCV64.execute_addi m33 _ (.Regidx 0) (.Regidx 14) 1 0 rfl (put14 m33 _)
  let t34 := advanceRegister c.base 33 t33 .x14 (1#64)
  obtain ⟨h33,l34⟩ := l33.writeReg (j:=34) e .x14 (1#64) rfl (by decide) rfl ex33
  have edge33 : Recorded c (event c.base 33) t33 t34 := h33.recorded rfl
  let m34 := prepared c.base 34 t34
  have lhs34 := (reg14 m34 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  have ex34 := execute_slli m34 _ (.Regidx 14) (.Regidx 14) _ lhs34 (put14 m34 _)
  let t35 := advanceRegister c.base 34 t34 .x14 (16384#64)
  obtain ⟨h34,l35⟩ := l34.writeReg (j:=35) e .x14 (16384#64) rfl (by decide) rfl ex34
  have edge34 : Recorded c (event c.base 34) t34 t35 := h34.recorded rfl
  let m35 := prepared c.base 35 t35
  have k13at35 : t35.regs.get? .x13 = some (c.q 768) := by
    simp (disch := decide) only [t35,t34,advance_other,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have lhs35 := (reg13 m35 _ ((prepare_read (by decide)).trans k13at35))
  have ex35 := Observed.RISCV64.execute_add m35 _ (.Regidx 14) (.Regidx 13) (.Regidx 13) _ _ lhs35 (reg14 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) (put13 m35 _)
  let t36 := advanceRegister c.base 35 t35 .x13 (field c.q 16)
  obtain ⟨h35,l36⟩ := l35.writeReg (j:=36) e .x13 (field c.q 16) rfl (by decide) rfl ex35
  have edge35 : Recorded c (event c.base 35) t35 t36 := h35.recorded rfl
  have k11at36 : t36.regs.get? .x11 = some (c.dst) := by
    simp (disch := decide) only [t36,t35,t34,t33,advance_other,store_other]
    exact r.out
  let t37 := storeAdvanced p c.base 36 t36 (c.dst+128) (field c.q 16)
  obtain ⟨h36,l37⟩ := l36.store (j:=37) (ptr:=c.dst) (a:=c.dst+128) (word:=field c.q 16) e
    (.Regidx 13) (.Regidx 11) 128 rfl ⟨16,by decide,rfl⟩ (aligned_offset _ 128 e.outAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans k11at36)) (reg13 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) rfl
  have edge36 : Recorded c (event c.base 36 (some (c.dst+128,8))) t36 t37 := by
    apply h36.recorded
    change event c.base 36 ((t36.regs.get? .x11).map (fun x => (x + 128#64,8))) = _
    rw [k11at36]
    rfl
  have mem := storeEq (t:=t36) r.mem (c.dst+128) (field c.q 16) p
  refine ⟨t37,?_,l37,?_,?_,mem⟩
  · exact edge32 (edge33 (edge34 (edge35 (edge36 (.done _)))))
  · simp (disch := decide) only [t37,t36,t35,t34,t33,advance_other,store_other]
    exact r.st
  · simp (disch := decide) only [t37,t36,t35,t34,t33,advance_other,store_other]
    exact r.out

theorem group17 (e : Boundary c p s) (r : Ready c p s t 37 17) :
    ∃ u, Segment c.base c.caller t [event c.base 37 (some (c.state+704,8)),
      event c.base 38,
      event c.base 39,
      event c.base 40 (some (c.dst+136,8))] u ∧ Ready c p s u 41 18 := by
  let t37 := t
  have l37 := r.live
  have v := readStage e 17 (by decide) 704 (by decide) (by decide)
  rw [← sameRead p r.mem] at v
  let t38 := advanceRegister c.base 37 t37 .x13 (c.q 704)
  obtain ⟨h37,l38⟩ := l37.load (j:=38) (ptr:=c.state) (a:=c.state+704) (word:=c.q 704) e
    (.Regidx 10) (.Regidx 13) 704 .x13 id rfl ⟨rfl,.inl ⟨704,by decide,by decide,rfl⟩⟩
    (aligned_offset _ 704 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r.st)) v put13 rfl (by decide) rfl
  have edge37 : Recorded c (event c.base 37 (some (c.state+704,8))) t37 t38 := by
    apply h37.recorded
    change event c.base 37 ((t37.regs.get? .x10).map (fun x => (x + 704#64,8))) = _
    rw [r.st]
    rfl
  let m38 := prepared c.base 38 t38
  have lhs38 := (reg13 m38 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  have ex38 := execute_srli m38 _ (.Regidx 13) (.Regidx 13) _ lhs38 (put13 m38 _)
  let t39 := advanceRegister c.base 38 t38 .x13 (c.q 704 >>> (1 : Nat))
  obtain ⟨h38,l39⟩ := l38.writeReg (j:=39) e .x13 (c.q 704 >>> (1 : Nat)) rfl (by decide) rfl ex38
  have edge38 : Recorded c (event c.base 38) t38 t39 := h38.recorded rfl
  let m39 := prepared c.base 39 t39
  have lhs39 := (reg13 m39 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  have ex39 := ShellSize.RISCV64.execute_andi m39 _ (.Regidx 13) (.Regidx 13) 1 _ lhs39 (put13 m39 _)
  let t40 := advanceRegister c.base 39 t39 .x13 (field c.q 17)
  obtain ⟨h39,l40⟩ := l39.writeReg (j:=40) e .x13 (field c.q 17) rfl (by decide) rfl ex39
  have edge39 : Recorded c (event c.base 39) t39 t40 := h39.recorded rfl
  have k11at40 : t40.regs.get? .x11 = some (c.dst) := by
    simp (disch := decide) only [t40,t39,t38,advance_other,store_other]
    exact r.out
  let t41 := storeAdvanced p c.base 40 t40 (c.dst+136) (field c.q 17)
  obtain ⟨h40,l41⟩ := l40.store (j:=41) (ptr:=c.dst) (a:=c.dst+136) (word:=field c.q 17) e
    (.Regidx 13) (.Regidx 11) 136 rfl ⟨17,by decide,rfl⟩ (aligned_offset _ 136 e.outAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans k11at40)) (reg13 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) rfl
  have edge40 : Recorded c (event c.base 40 (some (c.dst+136,8))) t40 t41 := by
    apply h40.recorded
    change event c.base 40 ((t40.regs.get? .x11).map (fun x => (x + 136#64,8))) = _
    rw [k11at40]
    rfl
  have mem := storeEq (t:=t40) r.mem (c.dst+136) (field c.q 17) p
  refine ⟨t41,?_,l41,?_,?_,mem⟩
  · exact edge37 (edge38 (edge39 (edge40 (.done _))))
  · simp (disch := decide) only [t41,t40,t39,t38,advance_other,store_other]
    exact r.st
  · simp (disch := decide) only [t41,t40,t39,t38,advance_other,store_other]
    exact r.out

theorem group18 (e : Boundary c p s) (r : Ready c p s t 41 18) :
    ∃ u, Segment c.base c.caller t [event c.base 41 (some (c.state+760,8)),
      event c.base 42 (some (c.dst+144,8))] u ∧ Ready c p s u 43 19 := by
  let t41 := t
  have l41 := r.live
  have v := readStage e 18 (by decide) 760 (by decide) (by decide)
  rw [← sameRead p r.mem] at v
  let t42 := advanceRegister c.base 41 t41 .x13 (c.q 760)
  obtain ⟨h41,l42⟩ := l41.load (j:=42) (ptr:=c.state) (a:=c.state+760) (word:=c.q 760) e
    (.Regidx 10) (.Regidx 13) 760 .x13 id rfl ⟨rfl,.inl ⟨760,by decide,by decide,rfl⟩⟩
    (aligned_offset _ 760 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r.st)) v put13 rfl (by decide) rfl
  have edge41 : Recorded c (event c.base 41 (some (c.state+760,8))) t41 t42 := by
    apply h41.recorded
    change event c.base 41 ((t41.regs.get? .x10).map (fun x => (x + 760#64,8))) = _
    rw [r.st]
    rfl
  have k11at42 : t42.regs.get? .x11 = some (c.dst) := by
    simp (disch := decide) only [t42,advance_other,store_other]
    exact r.out
  let t43 := storeAdvanced p c.base 42 t42 (c.dst+144) (field c.q 18)
  obtain ⟨h42,l43⟩ := l42.store (j:=43) (ptr:=c.dst) (a:=c.dst+144) (word:=field c.q 18) e
    (.Regidx 13) (.Regidx 11) 144 rfl ⟨18,by decide,rfl⟩ (aligned_offset _ 144 e.outAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans k11at42)) (reg13 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) rfl
  have edge42 : Recorded c (event c.base 42 (some (c.dst+144,8))) t42 t43 := by
    apply h42.recorded
    change event c.base 42 ((t42.regs.get? .x11).map (fun x => (x + 144#64,8))) = _
    rw [k11at42]
    rfl
  have mem := storeEq (t:=t42) r.mem (c.dst+144) (field c.q 18) p
  refine ⟨t43,?_,l43,?_,?_,mem⟩
  · exact edge41 (edge42 (.done _))
  · simp (disch := decide) only [t43,t42,advance_other,store_other]
    exact r.st
  · simp (disch := decide) only [t43,t42,advance_other,store_other]
    exact r.out

theorem group19 (e : Boundary c p s) (r : Ready c p s t 43 19) :
    ∃ u, Segment c.base c.caller t [event c.base 43 (some (c.dst+152,8))] u ∧ Ready c p s u 44 20 := by
  let t43 := t
  have l43 := r.live
  let t44 := storeAdvanced p c.base 43 t43 (c.dst+152) (field c.q 19)
  obtain ⟨h43,l44⟩ := l43.store (j:=44) (ptr:=c.dst) (a:=c.dst+152) (word:=field c.q 19) e
    (.Regidx 0) (.Regidx 11) 152 rfl ⟨19,by decide,rfl⟩ (aligned_offset _ 152 e.outAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans r.out)) rfl rfl
  have edge43 : Recorded c (event c.base 43 (some (c.dst+152,8))) t43 t44 := by
    apply h43.recorded
    change event c.base 43 ((t43.regs.get? .x11).map (fun x => (x + 152#64,8))) = _
    rw [r.out]
    rfl
  have mem := storeEq (t:=t43) r.mem (c.dst+152) (field c.q 19) p
  refine ⟨t44,?_,l44,?_,?_,mem⟩
  · exact edge43 (.done _)
  · simp (disch := decide) only [t44,advance_other,store_other]
    exact r.st
  · simp (disch := decide) only [t44,advance_other,store_other]
    exact r.out

end Libp2p.QuicConfig.RISCV64
