import Proofs.PeerScoreRISCV64Enter
import Proofs.PeerScoreRISCV64Cursor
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



def beginEvents (c : Call) :=
  saveEvents c ++ [event c.base 14,event c.base 15,event c.base 16 (some (c.a.now + 0,8)),
    event c.base 17,event c.base 18,event c.base 19,event c.base 20 (some (c.a.state + 920,8)),event c.base 21]

theorem beginScore (e : Boundary c p s) (f : File) :
    ∃ u, Segment c.base c.caller s f (beginEvents c) u (setD f 0 0) ∧
      Live c p s u (if c.a.q.scoring = 0 then 149 else 22) ∧ Frame c p s u ∧ Context c u ∧
      u.regs.get? .x10 = some c.a.peer := by
  obtain ⟨t14,entry,l14,fr14,in10,in11,in12,in13⟩ := enter e f
  have x14 : t14.regs.get? .x10 = some c.a.state := in10
  have ex14 := Observed.RISCV64.execute_addi (prepared c.base 14 t14) _ (.Regidx 10) (.Regidx 25)
    0 c.a.state (IdxFind.RISCV64.reg10 _ _ ((prepare_read (by decide)).trans x14)) (YamuxEmit.RISCV64.put25 _ _)
  have z14 : c.a.state + sign_extend (m:=64) (0 : BitVec 12) = c.a.state := BitVec.add_zero _
  rw [z14] at ex14
  obtain ⟨t15,r14,l15,k14,v14⟩ := l14.assign (j:=15) e f .x25 c.a.state rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _ ex14)
  have fr15 := fr14.change k14 (by decide)
  have x15 : t15.regs.get? .x11 = some c.a.peer := ((k14.gpr .x11 (by decide) (by decide)).trans in11)
  have ex15 := Observed.RISCV64.execute_addi (prepared c.base 15 t15) _ (.Regidx 11) (.Regidx 9)
    0 c.a.peer (IdxFind.RISCV64.reg11 _ _ ((prepare_read (by decide)).trans x15)) (YamuxEmit.RISCV64.put9 _ _)
  have z15 : c.a.peer + sign_extend (m:=64) (0 : BitVec 12) = c.a.peer := BitVec.add_zero _
  rw [z15] at ex15
  obtain ⟨t16,r15,l16,k15,v15⟩ := l15.assign (j:=16) e f .x9 c.a.peer rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _ ex15)
  have fr16 := fr15.change k15 (by decide)
  have x16 : t16.regs.get? .x12 = some c.a.now := ((k15.gpr .x12 (by decide) (by decide)).trans ((k14.gpr .x12 (by decide) (by decide)).trans in12))
  have clk : Operand c p t16 (c.a.now + 0) c.a.q.now := by
    change Operand c p t16 (c.a.now + 0#64) _
    rw [BitVec.add_zero]
    exact fr16.same.operand e (.inr ⟨rfl,rfl⟩) e.geometry.timeAligned e.inputs.now
  obtain ⟨t17,r16,l17,k16,v16⟩ := ld16 e l16 f x16 clk
  have fr17 := fr16.change k16 (by decide)
  have x17 : t17.regs.get? .x13 = some c.a.output := ((k16.gpr .x13 (by decide) (by decide)).trans ((k15.gpr .x13 (by decide) (by decide)).trans ((k14.gpr .x13 (by decide) (by decide)).trans in13)))
  have ex17 := Observed.RISCV64.execute_addi (prepared c.base 17 t17) _ (.Regidx 13) (.Regidx 24)
    0 c.a.output (IdxFind.RISCV64.reg13 _ _ ((prepare_read (by decide)).trans x17)) (YamuxEmit.RISCV64.put24 _ _)
  have z17 : c.a.output + sign_extend (m:=64) (0 : BitVec 12) = c.a.output := BitVec.add_zero _
  rw [z17] at ex17
  obtain ⟨t18,r17,l18,k17,v17⟩ := l17.assign (j:=18) e f .x24 c.a.output rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _ ex17)
  have fr18 := fr17.change k17 (by decide)
  have x18 : t18.regs.get? .x11 = some c.a.peer := ((k17.gpr .x11 (by decide) (by decide)).trans ((k16.gpr .x11 (by decide) (by decide)).trans ((k15.gpr .x11 (by decide) (by decide)).trans ((k14.gpr .x11 (by decide) (by decide)).trans in11))))
  have ex18 := Observed.RISCV64.execute_addi (prepared c.base 18 t18) _ (.Regidx 11) (.Regidx 10)
    0 c.a.peer (IdxFind.RISCV64.reg11 _ _ ((prepare_read (by decide)).trans x18)) (IdxFind.RISCV64.put10 _ _)
  have z18 : c.a.peer + sign_extend (m:=64) (0 : BitVec 12) = c.a.peer := BitVec.add_zero _
  rw [z18] at ex18
  obtain ⟨t19,r18,l19,k18,v18⟩ := l18.assign (j:=19) e f .x10 c.a.peer rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _ ex18)
  have fr19 := fr18.change k18 (by decide)
  have cur : Context c t19 := ⟨
    ((k18.gpr .x9 (by decide) (by decide)).trans ((k17.gpr .x9 (by decide) (by decide)).trans ((k16.gpr .x9 (by decide) (by decide)).trans v15))),
    ((k18.gpr .x21 (by decide) (by decide)).trans ((k17.gpr .x21 (by decide) (by decide)).trans v16)),
    ((k18.gpr .x24 (by decide) (by decide)).trans v17),
    ((k18.gpr .x25 (by decide) (by decide)).trans ((k17.gpr .x25 (by decide) (by decide)).trans ((k16.gpr .x25 (by decide) (by decide)).trans ((k15.gpr .x25 (by decide) (by decide)).trans v14))))⟩
  obtain ⟨a,r19,l20,k19⟩ := l19.move (j:=20) e f .total (.Regidx 0) 0 rfl rfl rfl rfl
  let g := setD f 0 0
  have state := (k19.gpr .x25 (by decide)).trans cur.state
  obtain ⟨b,r20,l21,k20,cfg⟩ := ld20 e l20 g state
    ((fr19.same.later k19.mem).header e 920 (by decide) (by decide) e.inputs.scoring)
  obtain ⟨u,r21,live,k21⟩ := branchSegment (j:=149) (k:=22) e l21 g 512 (.Regidx 5) (.Regidx 0)
    .BEQ c.a.q.scoring 0 rfl rfl rfl
    (IdxFind.RISCV64.reg5 _ _ ((prepare_read (by decide)).trans cfg)) rfl rfl
  simp only [BehaviourPenalty.RISCV64.branchTaken,beq_iff_eq] at live
  have keep := ((k19.thenChange k20).later k21).temps (by decide)
  exact ⟨u,entry.append (((((((r14.append r15).append r16).append r17).append r18).append r19).append r20).append r21),live,fr19.temps keep,cur.temps keep,
    (keep.gpr .x10 (by decide) (by decide)).trans v18⟩

end Libp2p.PeerScore.RISCV64
