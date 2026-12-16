import Proofs.YamuxStreamRISCV64Complete
noncomputable section
namespace Libp2p.YamuxStream.RISCV64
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


theorem allocate (e : Boundary c p s) (l : Live c p s t 36)
    (mem : t.mem = (found c p s).mem) (sp : t.regs.get? .x2 = some c.frame)
    (o : t.regs.get? .x12 = some c.actions) (bl : t.regs.get? .x14 = some c.q.backlog)
    (syn : c.q.side = 0) (miss : lookup c.q c.q.side = 0) (valid : peerID c.q = true)
    (space : c.q.backlog.toNat < 256) : Complete c p s t (opened c) := by
  obtain ⟨u,part,h,k,z⟩ := stepMake e l mem sp o bl
  have entry := e.makeEntry syn miss valid space u h k z
  obtain ⟨v,run,lv,sv,st,value,stack,same⟩ := updated e h z entry
  have co := (stack 64 (by decide)).trans (connCreating e)
  have inc := (stack 72 (by decide)).trans (incCreating e)
  obtain ⟨w,test,lw,mw,sw,slot⟩ := stepTestNew (w:=v) e lv rfl sv st value
  have dec := eligible syn miss ((parity c.q).mp valid)
  unfold opened
  apply extendCode part
  apply extendCall run
  apply extendCode test
  by_cases empty : StreamNew.slot c.q.stream = 0
  · rw [if_pos (show StreamNew.slot c.q.stream = 0#64 from empty)] at lw
    rw [if_pos empty]
    rw [if_pos (.inr empty)] at dec
    rw [zeroRef e empty] at same
    have eq := emptyMem e empty z entry run.2
    exact resetDone e lw mw sw syn miss valid dec (.inr ⟨space,empty,eq⟩) st co same
  · rw [if_neg (show StreamNew.slot c.q.stream ≠ 0#64 from empty)] at lw
    rw [if_neg empty]
    rw [if_neg (not_or.mpr ⟨Nat.not_le.mpr space,empty⟩)] at dec
    obtain ⟨y,ack,ly,my,sy⟩ := stepAck e lw mw sw slot st empty co inc
    have first := rowRest e st empty 24 (by decide) (by decide) 4
    have last := ownerChange e first 1536 (by decide) (by decide) (c.q.backlog+1)
    refine extendCode ack (done e ly sy my last ?_)
    rw [result,reference,dec]
    exact (same.both _ _).both _ _

theorem accept (e : Boundary c p s) (l : Live c p s t 33)
    (mem : t.mem = (found c p s).mem) (sp : t.regs.get? .x2 = some c.frame)
    (o : t.regs.get? .x12 = some c.actions) (co : t.regs.get? .x13 = some (c.state+conn c.q))
    (syn : c.q.side = 0) (miss : lookup c.q c.q.side = 0) (valid : peerID c.q = true) :
    Complete c p s t (admitted c) := by
  obtain ⟨u,part,lu,mu,su,ou,count⟩ := stepBacklog e l mem sp o co
  unfold admitted
  apply extendCode part
  by_cases full : 256 ≤ c.q.backlog.toNat
  · rw [if_pos full] at lu ⊢
    have dec := eligible syn miss ((parity c.q).mp valid)
    rw [if_pos (.inl full)] at dec
    refine resetDone e lu mu su syn miss valid dec (.inl ⟨full,rfl⟩) (foundRest e) (connFound e) ?_
    rw [found,miss]
    exact publish e (queryTemp e) _
  · rw [if_neg full] at lu ⊢
    exact allocate e lu mu su ou count syn miss valid (Nat.lt_of_not_ge full)

theorem inbound (e : Boundary c p s) (l : Live c p s t 26)
    (mem : t.mem = (found c p s).mem) (sp : t.regs.get? .x2 = some c.frame)
    (o : t.regs.get? .x12 = some c.actions)
    (val : t.regs.get? .x13 = some (lookup c.q c.q.side)) (syn : c.q.side = 0) :
    Complete c p s t (incoming c) := by
  obtain ⟨x,part,lx,mx,sx,ox⟩ := stepDuplicate e l mem sp o val
  unfold incoming
  apply extendCode part
  by_cases miss : lookup c.q c.q.side = 0
  · rw [if_neg (show ¬ (lookup c.q c.q.side ≠ 0#64) from fun g => g miss)] at lx
    rw [if_pos miss]
    obtain ⟨y,path,ly,my,sy,oy,co⟩ := stepParity e lx mx sx ox
    unfold uniqueSyn
    apply extendCode path
    by_cases bad : (c.q.flags ^^^ c.q.stream.wire) &&& 1#64 = 0#64
    · rw [if_pos bad] at ly
      rw [if_neg (fun h => (parity c.q).mp h bad)]
      exact protocol e ly my sy oy (wrong syn bad)
    · rw [if_neg bad] at ly
      have valid := (parity c.q).mpr bad
      rw [if_pos valid]
      exact accept e ly my sy oy co syn miss valid
  · rw [if_pos (show lookup c.q c.q.side ≠ 0#64 from miss)] at lx
    rw [if_neg miss]
    exact protocol e lx mx sx ox (duplicate syn miss)

theorem verified (e : Boundary c p s) :
    ∃ v, Run c p s v ∧ Stable p s v ∧ v.regs.get? .PC = some c.caller ∧
      v.regs.get? .x2 = some c.stack ∧ v.regs.get? .x1 = some c.caller ∧
      v.regs.get? .x10 = some 0#64 ∧ Delta p c.owned s v ∧ Delta p c.scratch (result c p s) v := by
  obtain ⟨u,part,st,args,mem⟩ := start e
  obtain ⟨v,run,lv,mv,sv⟩ := firstFind e st args mem (e.firstEntry u st args mem)
  obtain ⟨w,branch,lw,mw,sw,o,val⟩ := stepBranch e lv mv sv
  change Complete c p s s (route c)
  unfold route
  apply extendCode part
  apply extendCall run
  apply extendCode branch
  by_cases syn : c.q.side = 0
  · rw [if_pos (show c.q.side = 0#64 from syn)] at lw
    rw [if_pos syn]
    exact inbound e lw mw sw o val syn
  · rw [if_neg (show c.q.side ≠ 0#64 from syn)] at lw
    rw [if_neg syn]
    exact outbound e lw mw sw o val syn

end Libp2p.YamuxStream.RISCV64
