import Proofs.PeerDownRISCV64Reserved
noncomputable section
namespace Libp2p.PeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem actionEnd {base stop : Address} {s t : Machine} {trace : List ShellEvent.RISCV64.Observation}
    (run : ShellEvent.RISCV64.FirstReturn base stop s trace t) : t.regs.get? .PC = some stop := by
  induction run with
  | done _ returned => exact returned
  | next _ _ _ _ _ _ _ _ ih => exact ih

def staged (c : Call) (x : Word) := early c x ∨ c.a.actionBytes x
theorem stagedOwned (x : Word) (h : staged c x) : c.owned x :=
  Or.elim h (earlyOwned _) fun ha => .inr (.inr (.inl ha))

theorem extend (h : Stable p s t) (z : ShellEvent.RISCV64.Stable p t u)
    : Stable p s u := by
  refine ⟨?_,z.tags.trans h.tags,z.effects.trans h.effects,z.cycles.trans h.cycles,
    z.choices.trans h.choices,h.ordinary.trans z.memory,?_⟩
  · intro i hi fc ms
    have smaller : ShellEvent.RISCV64.volatile i = false := by
      cases i <;> first | rfl | contradiction
    exact (z.registers _ smaller).trans (h.registers _ hi fc ms)
  · rw [z.registers .fcsr rfl,z.registers .mstatus rfl];exact h.control


theorem action (e : Boundary c p s) (h : Live c p s t 9) (sp : t.regs.get? .x2 = some c.frame)
    (d : Delta p (early c) s t) (slots : Slots c p t) :
    ∃ m u, Segment c.base c.caller t (prepareActionEvents c) m ∧
      ShellEvent.RISCV64.Boundary p m (c.base-79920) c.a.actions c.work (c.base+64) c.a.q.action ∧
      (m.regs.get? .x10 = some c.a.actions ∧ m.regs.get? .x11 = some c.work) ∧
      m.mem = (storeWord p (storeWord p t (c.frame) (80)) (c.frame+8) (8)).mem ∧
      ActionReserve.RISCV64.Run m u (c.base-79920) c.a.actions c.work (c.base+64) c.a.q.action ∧
      Live c p s u 16 ∧ u.regs.get? .x2 = some c.frame ∧ controls u = controls t ∧
      u.regs.get? .x10 = some (ShellEvent.status c.a.q.action) ∧
      u.mem = (reserved c p m).mem ∧ Slots c p u ∧ Delta p (staged c) s u ∧
      (ShellEvent.Fits c.a.q.action → loadWord p u (c.a.actions+16) =
        word (ShellEvent.newCount c.a.q.action)) := by
  obtain ⟨m,pre,st,pc,ra,spm,flags,addr,query,mem⟩ := prepareAction e h sp slots
  obtain ⟨d1,sl,size,kind⟩ := actionFrame (u:=m) e slots mem
  have before := d.chain d1 (fun _ => Or.inl)
  have entry := e.actionEnvironment m st (before.widen earlyOwned) pc ra spm addr query
    e.geometry.action (headerBefore e before) size kind
  obtain ⟨u,run,fr,status,out⟩ := ShellEvent.RISCV64.call entry
  obtain ⟨d2,count⟩ := reservedFrame (u:=u) e entry out
  have after := (before.widen (Q:=staged c) (fun _ => Or.inl)).chain d2 (fun _ => Or.inr)
  refine ⟨m,u,pre,entry,⟨addr,query⟩,mem,run.serial,⟨extend st fr,keepImage e after stagedOwned,actionEnd run.serial⟩,
    (fr.registers .x2 rfl).trans spm,?_,status,out,actionSlots e d2 sl,after,count⟩
  rw [← flags,controls,controls,fr.registers .fcsr rfl,fr.registers .mstatus rfl]

end Libp2p.PeerDown.RISCV64
