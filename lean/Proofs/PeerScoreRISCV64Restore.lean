import Models.PeerScoreRISCV64ABI
import Proofs.PeerScoreRISCV64Local
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Discv5.Baseline
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}



def restoreEvents (c : Call) : List Observation :=
  [event c.base 150,
   event c.base 151 (some (c.frame + word 0,8)),
   event c.base 152 (some (c.frame + word 8,8)),
   event c.base 153 (some (c.frame + word 16,8)),
   event c.base 154 (some (c.frame + word 24,8)),
   event c.base 155 (some (c.frame + word 32,8)),
   event c.base 156 (some (c.frame + word 40,8)),
   event c.base 157 (some (c.frame + word 48,8)),
   event c.base 158 (some (c.frame + word 56,8)),
   event c.base 159 (some (c.frame + word 64,8)),
   event c.base 160 (some (c.frame + word 72,8)),
   event c.base 161 (some (c.frame + word 80,8)),
   event c.base 162 (some (c.frame + word 88,8)),
   event c.base 163 (some (c.frame + word 96,8)),
   event c.base 164]

theorem restore (e : Boundary c p s) (l150 : Live c p s t 150) (fr : Frame c p s t) (f : File) :
    ∃ u, Segment c.base c.caller t f (restoreEvents c) u f ∧ Live c p s u 165 ∧
      u.mem = t.mem ∧ Restored c s u := by
  obtain ⟨t151,r150,l151,k150,z⟩ := l150.assign (j:=151) e f .x10 0#64 rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _
      (Observed.RISCV64.execute_addi _ _ (.Regidx 0) (.Regidx 10) 0 0 rfl (IdxFind.RISCV64.put10 _ _)))
  have fr151 := fr.mem k150.mem (k150.gpr .x2 (by decide) (by decide))
  obtain ⟨t152,r151,l152,k151,y151⟩ := l151.slotLoad (b:=152) e f fr151.sp (.Regidx 1) .x1
    (fun v => v) 0 0 (by decide) (by decide) rfl rfl ConnHandle.RISCV64.write_x1 rfl (by decide) (by decide) rfl
  have x1 := y151.trans (congrArg some fr151.saved.link)
  have fr152 := fr151.mem k151.mem (k151.gpr .x2 (by decide) (by decide))
  obtain ⟨t153,r152,l153,k152,y152⟩ := l152.slotLoad (b:=153) e f fr152.sp (.Regidx 8) .x8
    (fun v => v) 8 8 (by decide) (by decide) rfl rfl YamuxEmit.RISCV64.put8 rfl (by decide) (by decide) rfl
  have x8 := y152.trans (fr152.saved.x8)
  have fr153 := fr152.mem k152.mem (k152.gpr .x2 (by decide) (by decide))
  obtain ⟨t154,r153,l154,k153,y153⟩ := l153.slotLoad (b:=154) e f fr153.sp (.Regidx 9) .x9
    (fun v => v) 16 16 (by decide) (by decide) rfl rfl YamuxEmit.RISCV64.put9 rfl (by decide) (by decide) rfl
  have x9 := y153.trans (fr153.saved.x9)
  have fr154 := fr153.mem k153.mem (k153.gpr .x2 (by decide) (by decide))
  obtain ⟨t155,r154,l155,k154,y154⟩ := l154.slotLoad (b:=155) e f fr154.sp (.Regidx 18) .x18
    (fun v => v) 24 24 (by decide) (by decide) rfl rfl YamuxEmit.RISCV64.put18 rfl (by decide) (by decide) rfl
  have x18 := y154.trans (fr154.saved.x18)
  have fr155 := fr154.mem k154.mem (k154.gpr .x2 (by decide) (by decide))
  obtain ⟨t156,r155,l156,k155,y155⟩ := l155.slotLoad (b:=156) e f fr155.sp (.Regidx 19) .x19
    (fun v => v) 32 32 (by decide) (by decide) rfl rfl YamuxEmit.RISCV64.put19 rfl (by decide) (by decide) rfl
  have x19 := y155.trans (fr155.saved.x19)
  have fr156 := fr155.mem k155.mem (k155.gpr .x2 (by decide) (by decide))
  obtain ⟨t157,r156,l157,k156,y156⟩ := l156.slotLoad (b:=157) e f fr156.sp (.Regidx 20) .x20
    (fun v => v) 40 40 (by decide) (by decide) rfl rfl YamuxEmit.RISCV64.put20 rfl (by decide) (by decide) rfl
  have x20 := y156.trans (fr156.saved.x20)
  have fr157 := fr156.mem k156.mem (k156.gpr .x2 (by decide) (by decide))
  obtain ⟨t158,r157,l158,k157,y157⟩ := l157.slotLoad (b:=158) e f fr157.sp (.Regidx 21) .x21
    (fun v => v) 48 48 (by decide) (by decide) rfl rfl YamuxEmit.RISCV64.put21 rfl (by decide) (by decide) rfl
  have x21 := y157.trans (fr157.saved.x21)
  have fr158 := fr157.mem k157.mem (k157.gpr .x2 (by decide) (by decide))
  obtain ⟨t159,r158,l159,k158,y158⟩ := l158.slotLoad (b:=159) e f fr158.sp (.Regidx 22) .x22
    (fun v => v) 56 56 (by decide) (by decide) rfl rfl YamuxEmit.RISCV64.put22 rfl (by decide) (by decide) rfl
  have x22 := y158.trans (fr158.saved.x22)
  have fr159 := fr158.mem k158.mem (k158.gpr .x2 (by decide) (by decide))
  obtain ⟨t160,r159,l160,k159,y159⟩ := l159.slotLoad (b:=160) e f fr159.sp (.Regidx 23) .x23
    (fun v => v) 64 64 (by decide) (by decide) rfl rfl YamuxEmit.RISCV64.put23 rfl (by decide) (by decide) rfl
  have x23 := y159.trans (fr159.saved.x23)
  have fr160 := fr159.mem k159.mem (k159.gpr .x2 (by decide) (by decide))
  obtain ⟨t161,r160,l161,k160,y160⟩ := l160.slotLoad (b:=161) e f fr160.sp (.Regidx 24) .x24
    (fun v => v) 72 72 (by decide) (by decide) rfl rfl YamuxEmit.RISCV64.put24 rfl (by decide) (by decide) rfl
  have x24 := y160.trans (fr160.saved.x24)
  have fr161 := fr160.mem k160.mem (k160.gpr .x2 (by decide) (by decide))
  obtain ⟨t162,r161,l162,k161,y161⟩ := l161.slotLoad (b:=162) e f fr161.sp (.Regidx 25) .x25
    (fun v => v) 80 80 (by decide) (by decide) rfl rfl YamuxEmit.RISCV64.put25 rfl (by decide) (by decide) rfl
  have x25 := y161.trans (fr161.saved.x25)
  have fr162 := fr161.mem k161.mem (k161.gpr .x2 (by decide) (by decide))
  obtain ⟨t163,r162,l163,k162,y162⟩ := l162.slotLoad (b:=163) e f fr162.sp (.Regidx 26) .x26
    (fun v => v) 88 88 (by decide) (by decide) rfl rfl YamuxEmit.RISCV64.put26 rfl (by decide) (by decide) rfl
  have x26 := y162.trans (fr162.saved.x26)
  have fr163 := fr162.mem k162.mem (k162.gpr .x2 (by decide) (by decide))
  obtain ⟨t164,r163,l164,k163,y163⟩ := l163.slotLoad (b:=164) e f fr163.sp (.Regidx 27) .x27
    (fun v => v) 96 96 (by decide) (by decide) rfl rfl YamuxEmit.RISCV64.put27 rfl (by decide) (by decide) rfl
  have x27 := y163.trans (fr163.saved.x27)
  have fr164 := fr163.mem k163.mem (k163.gpr .x2 (by decide) (by decide))

  have ex := MplexHeader.RISCV64.execute_stack_adjust (prepared c.base 164 t164) c.frame (176#12)
    ((prepare_read (by decide)).trans fr164.sp)
  have adjust : c.frame + (176#12).signExtend 64 = c.stack := by
    change c.stack - 176#64 + 176#64 = _
    exact BitVec.sub_add_cancel _ _
  rw [adjust] at ex
  obtain ⟨u,r164,l165,k164,stack⟩ := l164.assign (j:=165) e f .x2 c.stack rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _ ex)
  refine ⟨u,((((((((((((((r150.append r151).append r152).append r153).append r154).append r155).append r156).append r157).append r158).append r159).append r160).append r161).append r162).append r163).append r164),l165,?_,?_,stack,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · rw [k164.mem, k163.mem, k162.mem, k161.mem, k160.mem, k159.mem, k158.mem, k157.mem, k156.mem, k155.mem, k154.mem, k153.mem, k152.mem, k151.mem, k150.mem]
  · rw [k164.gpr .x10 (by decide) (by decide),
        k163.gpr .x10 (by decide) (by decide),
        k162.gpr .x10 (by decide) (by decide),
        k161.gpr .x10 (by decide) (by decide),
        k160.gpr .x10 (by decide) (by decide),
        k159.gpr .x10 (by decide) (by decide),
        k158.gpr .x10 (by decide) (by decide),
        k157.gpr .x10 (by decide) (by decide),
        k156.gpr .x10 (by decide) (by decide),
        k155.gpr .x10 (by decide) (by decide),
        k154.gpr .x10 (by decide) (by decide),
        k153.gpr .x10 (by decide) (by decide),
        k152.gpr .x10 (by decide) (by decide),
        k151.gpr .x10 (by decide) (by decide),
        z]
  · rw [k164.gpr .x1 (by decide) (by decide),
        k163.gpr .x1 (by decide) (by decide),
        k162.gpr .x1 (by decide) (by decide),
        k161.gpr .x1 (by decide) (by decide),
        k160.gpr .x1 (by decide) (by decide),
        k159.gpr .x1 (by decide) (by decide),
        k158.gpr .x1 (by decide) (by decide),
        k157.gpr .x1 (by decide) (by decide),
        k156.gpr .x1 (by decide) (by decide),
        k155.gpr .x1 (by decide) (by decide),
        k154.gpr .x1 (by decide) (by decide),
        k153.gpr .x1 (by decide) (by decide),
        k152.gpr .x1 (by decide) (by decide),
        x1]
  · rw [k164.gpr .x8 (by decide) (by decide),
        k163.gpr .x8 (by decide) (by decide),
        k162.gpr .x8 (by decide) (by decide),
        k161.gpr .x8 (by decide) (by decide),
        k160.gpr .x8 (by decide) (by decide),
        k159.gpr .x8 (by decide) (by decide),
        k158.gpr .x8 (by decide) (by decide),
        k157.gpr .x8 (by decide) (by decide),
        k156.gpr .x8 (by decide) (by decide),
        k155.gpr .x8 (by decide) (by decide),
        k154.gpr .x8 (by decide) (by decide),
        k153.gpr .x8 (by decide) (by decide),
        x8]
  · rw [k164.gpr .x9 (by decide) (by decide),
        k163.gpr .x9 (by decide) (by decide),
        k162.gpr .x9 (by decide) (by decide),
        k161.gpr .x9 (by decide) (by decide),
        k160.gpr .x9 (by decide) (by decide),
        k159.gpr .x9 (by decide) (by decide),
        k158.gpr .x9 (by decide) (by decide),
        k157.gpr .x9 (by decide) (by decide),
        k156.gpr .x9 (by decide) (by decide),
        k155.gpr .x9 (by decide) (by decide),
        k154.gpr .x9 (by decide) (by decide),
        x9]
  · rw [k164.gpr .x18 (by decide) (by decide),
        k163.gpr .x18 (by decide) (by decide),
        k162.gpr .x18 (by decide) (by decide),
        k161.gpr .x18 (by decide) (by decide),
        k160.gpr .x18 (by decide) (by decide),
        k159.gpr .x18 (by decide) (by decide),
        k158.gpr .x18 (by decide) (by decide),
        k157.gpr .x18 (by decide) (by decide),
        k156.gpr .x18 (by decide) (by decide),
        k155.gpr .x18 (by decide) (by decide),
        x18]
  · rw [k164.gpr .x19 (by decide) (by decide),
        k163.gpr .x19 (by decide) (by decide),
        k162.gpr .x19 (by decide) (by decide),
        k161.gpr .x19 (by decide) (by decide),
        k160.gpr .x19 (by decide) (by decide),
        k159.gpr .x19 (by decide) (by decide),
        k158.gpr .x19 (by decide) (by decide),
        k157.gpr .x19 (by decide) (by decide),
        k156.gpr .x19 (by decide) (by decide),
        x19]
  · rw [k164.gpr .x20 (by decide) (by decide),
        k163.gpr .x20 (by decide) (by decide),
        k162.gpr .x20 (by decide) (by decide),
        k161.gpr .x20 (by decide) (by decide),
        k160.gpr .x20 (by decide) (by decide),
        k159.gpr .x20 (by decide) (by decide),
        k158.gpr .x20 (by decide) (by decide),
        k157.gpr .x20 (by decide) (by decide),
        x20]
  · rw [k164.gpr .x21 (by decide) (by decide),
        k163.gpr .x21 (by decide) (by decide),
        k162.gpr .x21 (by decide) (by decide),
        k161.gpr .x21 (by decide) (by decide),
        k160.gpr .x21 (by decide) (by decide),
        k159.gpr .x21 (by decide) (by decide),
        k158.gpr .x21 (by decide) (by decide),
        x21]
  · rw [k164.gpr .x22 (by decide) (by decide),
        k163.gpr .x22 (by decide) (by decide),
        k162.gpr .x22 (by decide) (by decide),
        k161.gpr .x22 (by decide) (by decide),
        k160.gpr .x22 (by decide) (by decide),
        k159.gpr .x22 (by decide) (by decide),
        x22]
  · rw [k164.gpr .x23 (by decide) (by decide),
        k163.gpr .x23 (by decide) (by decide),
        k162.gpr .x23 (by decide) (by decide),
        k161.gpr .x23 (by decide) (by decide),
        k160.gpr .x23 (by decide) (by decide),
        x23]
  · rw [k164.gpr .x24 (by decide) (by decide),
        k163.gpr .x24 (by decide) (by decide),
        k162.gpr .x24 (by decide) (by decide),
        k161.gpr .x24 (by decide) (by decide),
        x24]
  · rw [k164.gpr .x25 (by decide) (by decide),
        k163.gpr .x25 (by decide) (by decide),
        k162.gpr .x25 (by decide) (by decide),
        x25]
  · rw [k164.gpr .x26 (by decide) (by decide),
        k163.gpr .x26 (by decide) (by decide),
        x26]
  · rw [k164.gpr .x27 (by decide) (by decide),
        x27]

theorem finish (e : Boundary c p s) (l : Live c p s t 165) (f : File) (ok : Restored c s t) :
    ∃ u, Segment c.base c.caller t f [event c.base 165] u f ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.mem = t.mem ∧ Restored c s u := by
  have prep : Stable p s (prepared c.base 165 t) := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  have ex := MplexHeader.RISCV64.execute_saved_return (prepared c.base 165 t) c.caller
    (sequentialTarget c.base 165) ((prepare_read (by decide)).trans ok.link) (read_put _ _ _)
    e.returnEven profile.1 profile.2.1
  have edge : Edge c 165 t (returns c.base c.caller t) :=
    l.step e (fun g => integer_run g _ ex) (read_put _ _ _)
  have same (r : Register) (h : integer r) :
      (returns c.base c.caller t).regs.get? r = t.regs.get? r := by
    rw [returns,getOther _ _ _ _ h.1,getOther _ _ _ _ h.2.1,prepare_read h.2.1]
  refine ⟨returns c.base c.caller t,edge f (.done _ _), (prep.put .nextPC _ rfl).put .PC _ rfl,
    read_put _ _ _,rfl,?_⟩
  exact ⟨(same .x10 (by decide)).trans ok.status,
    (same .x2 (by decide)).trans ok.stack,
    (same .x1 (by decide)).trans ok.link,
    (same .x8 (by decide)).trans ok.x8,
    (same .x9 (by decide)).trans ok.x9,
    (same .x18 (by decide)).trans ok.x18,
    (same .x19 (by decide)).trans ok.x19,
    (same .x20 (by decide)).trans ok.x20,
    (same .x21 (by decide)).trans ok.x21,
    (same .x22 (by decide)).trans ok.x22,
    (same .x23 (by decide)).trans ok.x23,
    (same .x24 (by decide)).trans ok.x24,
    (same .x25 (by decide)).trans ok.x25,
    (same .x26 (by decide)).trans ok.x26,
    (same .x27 (by decide)).trans ok.x27⟩

end Libp2p.PeerScore.RISCV64
