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


def ipArgsEvents (c : Call) : List Observation :=
  [event c.base 126,
   event c.base 127,
   event c.base 128]

theorem ipArgs (e : Boundary c p s) (l126 : Live c p s t 126) (fr : Frame c p s t)
    (f : File) (cur : Context c t) {total : Word}
    (s112 : slotValue c p t 112 = total) :
    ∃ u, Segment c.base c.caller t f (ipArgsEvents c) u f ∧ Live c p s u 129 ∧
      Frame c p s u ∧ Context c u ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some ((c.a.peer) + 96) ∧
      u.regs.get? .x12 = some ((c.frame) + 120) ∧
      slotValue c p u 112 = total := by
  have ex126 := Observed.RISCV64.execute_addi (prepared c.base 126 t) _ (.Regidx 25) (.Regidx 10) 0 (c.a.state) (YamuxEmit.RISCV64.reg25 _ _ ((prepare_read (by decide)).trans cur.state)) (IdxFind.RISCV64.put10 _ _)
  have z126 : (c.a.state) + sign_extend (m:=64) (0 : BitVec 12) = (c.a.state) := BitVec.add_zero _
  rw [z126] at ex126
  obtain ⟨t127,r126,l127,k126,v126⟩ := l126.assign (j:=127) e f .x10 (c.a.state) rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _ ex126)
  have fr127 := fr.mem k126.mem (k126.gpr .x2 (by decide) (by decide))
  obtain ⟨t128,r127,l128,k127,v127⟩ := l127.assign (j:=128) e f .x11 ((c.a.peer) + 96) rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _ (Observed.RISCV64.execute_addi _ _ (.Regidx 9) (.Regidx 11) 96 (c.a.peer) (YamuxEmit.RISCV64.reg9 _ _ ((prepare_read (by decide)).trans ((k126.gpr .x9 (by decide) (by decide)).trans cur.peer))) (IdxFind.RISCV64.put11 _ _)))
  have fr128 := fr127.mem k127.mem (k127.gpr .x2 (by decide) (by decide))
  obtain ⟨t129,r128,l129,k128,v128⟩ := l128.assign (j:=129) e f .x12 ((c.frame) + 120) rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _ (Observed.RISCV64.execute_addi _ _ (.Regidx 2) (.Regidx 12) 120 (c.frame) (ConnHandle.RISCV64.read_x2 _ _ ((prepare_read (by decide)).trans fr128.sp)) (IdxFind.RISCV64.put12 _ _)))
  have fr129 := fr128.mem k128.mem (k128.gpr .x2 (by decide) (by decide))
  have out9 : t129.regs.get? .x9 = some (c.a.peer) :=
    ((k128.gpr .x9 (by decide) (by decide)).trans ((k127.gpr .x9 (by decide) (by decide)).trans ((k126.gpr .x9 (by decide) (by decide)).trans cur.peer)))
  have out21 : t129.regs.get? .x21 = some (c.a.q.now) :=
    ((k128.gpr .x21 (by decide) (by decide)).trans ((k127.gpr .x21 (by decide) (by decide)).trans ((k126.gpr .x21 (by decide) (by decide)).trans cur.now)))
  have out24 : t129.regs.get? .x24 = some (c.a.output) :=
    ((k128.gpr .x24 (by decide) (by decide)).trans ((k127.gpr .x24 (by decide) (by decide)).trans ((k126.gpr .x24 (by decide) (by decide)).trans cur.output)))
  have out25 : t129.regs.get? .x25 = some (c.a.state) :=
    ((k128.gpr .x25 (by decide) (by decide)).trans ((k127.gpr .x25 (by decide) (by decide)).trans ((k126.gpr .x25 (by decide) (by decide)).trans cur.state)))
  have out10 : t129.regs.get? .x10 = some (c.a.state) :=
    ((k128.gpr .x10 (by decide) (by decide)).trans ((k127.gpr .x10 (by decide) (by decide)).trans v126))
  have out11 : t129.regs.get? .x11 = some ((c.a.peer) + 96) :=
    ((k128.gpr .x11 (by decide) (by decide)).trans v127)
  have out12 : t129.regs.get? .x12 = some ((c.frame) + 120) :=
    v128
  have slot112 : slotValue c p t129 112 = total :=
    ((slotMem k128.mem c p 112).trans ((slotMem k127.mem c p 112).trans ((slotMem k126.mem c p 112).trans s112)))
  exact ⟨t129,((r126.append r127).append r128),l129,fr129,⟨out9,out21,out24,out25⟩,out10,out11,out12,slot112⟩

end Libp2p.PeerScore.RISCV64
