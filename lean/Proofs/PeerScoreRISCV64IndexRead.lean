import Proofs.PeerScoreRISCV64Context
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


def indexReadEvents (c : Call) : List Observation :=
  [event c.base 28 (some (c.frame + word 136,8)),
   event c.base 29,
   event c.base 30]

theorem indexRead (e : Boundary c p s) (l28 : Live c p s t 28) (fr : Frame c p s t)
    (f : File) (cur : Context c t)
    (s136 : slotValue c p t 136 = word c.a.index) :
    ∃ u, Segment c.base c.caller t f (indexReadEvents c) u f ∧ Live c p s u 31 ∧
      Frame c p s u ∧ Context c u ∧
      u.regs.get? .x18 = some (word c.a.index) ∧
      u.regs.get? .x19 = some (0#64) := by
  obtain ⟨t29,r28,l29,k28,v28⟩ := l28.slotLoad (b:=29) e f fr.sp (.Regidx 10) .x10 (fun x => x)
    136 136 (by decide) (by decide) rfl rfl IdxFind.RISCV64.put10 rfl (by decide) (by decide) rfl
  have value28 := v28.trans (congrArg some s136)
  have fr29 := fr.mem k28.mem (k28.gpr .x2 (by decide) (by decide))
  have ex29 := Observed.RISCV64.execute_addi (prepared c.base 29 t29) _ (.Regidx 10) (.Regidx 18) 0 (word c.a.index) (IdxFind.RISCV64.reg10 _ _ ((prepare_read (by decide)).trans value28)) (YamuxEmit.RISCV64.put18 _ _)
  have z29 : (word c.a.index) + sign_extend (m:=64) (0 : BitVec 12) = (word c.a.index) := BitVec.add_zero _
  rw [z29] at ex29
  obtain ⟨t30,r29,l30,k29,v29⟩ := l29.assign (j:=30) e f .x18 (word c.a.index) rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _ ex29)
  have fr30 := fr29.mem k29.mem (k29.gpr .x2 (by decide) (by decide))
  have ex30 := Observed.RISCV64.execute_addi (prepared c.base 30 t30) _ (.Regidx 0) (.Regidx 19) 0 (0#64) rfl (YamuxEmit.RISCV64.put19 _ _)
  have z30 : (0#64) + sign_extend (m:=64) (0 : BitVec 12) = (0#64) := BitVec.add_zero _
  rw [z30] at ex30
  obtain ⟨t31,r30,l31,k30,v30⟩ := l30.assign (j:=31) e f .x19 (0#64) rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _ ex30)
  have fr31 := fr30.mem k30.mem (k30.gpr .x2 (by decide) (by decide))
  have out9 : t31.regs.get? .x9 = some (c.a.peer) :=
    ((k30.gpr .x9 (by decide) (by decide)).trans ((k29.gpr .x9 (by decide) (by decide)).trans ((k28.gpr .x9 (by decide) (by decide)).trans cur.peer)))
  have out21 : t31.regs.get? .x21 = some (c.a.q.now) :=
    ((k30.gpr .x21 (by decide) (by decide)).trans ((k29.gpr .x21 (by decide) (by decide)).trans ((k28.gpr .x21 (by decide) (by decide)).trans cur.now)))
  have out24 : t31.regs.get? .x24 = some (c.a.output) :=
    ((k30.gpr .x24 (by decide) (by decide)).trans ((k29.gpr .x24 (by decide) (by decide)).trans ((k28.gpr .x24 (by decide) (by decide)).trans cur.output)))
  have out25 : t31.regs.get? .x25 = some (c.a.state) :=
    ((k30.gpr .x25 (by decide) (by decide)).trans ((k29.gpr .x25 (by decide) (by decide)).trans ((k28.gpr .x25 (by decide) (by decide)).trans cur.state)))
  have out18 : t31.regs.get? .x18 = some (word c.a.index) :=
    ((k30.gpr .x18 (by decide) (by decide)).trans v29)
  have out19 : t31.regs.get? .x19 = some (0#64) :=
    v30
  exact ⟨t31,((r28.append r29).append r30),l31,fr31,⟨out9,out21,out24,out25⟩,out18,out19⟩

end Libp2p.PeerScore.RISCV64
