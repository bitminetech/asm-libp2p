import Proofs.PeerDownRISCV64Carry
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



theorem copiedStable (h : Stable p s t) (fr : Copy.RISCV64.Stable p t u)
    : Stable p s u := by
  have z := fr.1
  refine ⟨?_,z.tags.trans h.tags,z.effects.trans h.effects,z.cycles.trans h.cycles,
    z.choices.trans h.choices,h.ordinary.trans fr.2,?_⟩
  · intro i hi fc ms
    have smaller : Copy.RISCV64.volatile i = false := by
      cases i <;> first | rfl | contradiction
    exact (z.registers _ smaller).trans (h.registers _ hi fc ms)
  · rw [z.registers .fcsr rfl,z.registers .mstatus rfl];exact h.control



theorem emit (e : Boundary c p s) (h : Live c p s t 17) (sp : t.regs.get? .x2 = some c.frame)
    (d : Delta p (staged c) s t) (slots : Slots c p t)
    (room : ShellEvent.Fits c.a.q.action) (count : loadWord p t (c.a.actions+16) =
      word (ShellEvent.newCount c.a.q.action)) :
    ∃ v m u, Segment c.base c.caller t (publishEvents c) v ∧
      Segment c.base c.caller v (copyJobEvents c) m ∧
      Copy.RISCV64.Entry p (c.base-81344) c.work c.a.source c.a.target (c.base+164) c.buffers m ∧ (m.regs.get? .x10 = some c.work ∧ m.regs.get? .x11 = some c.a.source ∧ m.regs.get? .x12 = some c.a.target) ∧
      m.mem = (storeWord p (storeWord p (storeWord p (storeWord p (storeWord p (storeWord p v (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0)) (c.frame+40) (word c.a.q.id.length)).mem ∧
      Copy.RISCV64.Serial (c.base-81344) c.work c.a.source c.a.target (c.base+164) p m u ∧
      v.mem = (storeWord p (storeWord p t (c.a.record+16) (handle c.a.q)) (c.a.record+24) (word c.a.q.id.length)).mem ∧
      Descriptor c.a (loadWord p m) c.work ∧
      Copy.RISCV64.readCopyJob p m c.work = jobWords c.a ∧
      Copy.RISCV64.Status u 0 ∧
      CopyView c.a (p.view m).byteAt (p.view u).byteAt ∧
      Delivered c.a ((p.view u).byteAt) ∧
      Live c p s u 41 ∧ u.regs.get? .x2 = some c.frame ∧
      controls u = controls t ∧ Slots c p u ∧ Delta p (staged c) s u := by
  obtain ⟨v,first,hv,edits,fv,spv,peer,size,record⟩ :=
    publish e h sp slots (sourceWords e d) room count
  have d1 := recordFrame (t:=t) (u:=v) e room edits
  have sl1 := actionSlots e d1 slots
  obtain ⟨m,second,held,pc,link,spm,fm,work,src,dst,mem⟩ := copyJob e hv spv peer size record
  obtain ⟨d2,sl2,w0,w1,w2,w3,w4,w5⟩ := jobFrame (u:=m) e sl1 mem
  have desc : Descriptor c.a (loadWord p m) c.work := by
    exact ⟨w0,w1,w2,w3,w4,w5⟩
  have job := jobRead desc
  have before := (d.chain d1 (fun _ => Or.inr)).chain d2 (fun _ h => .inl (.inl h))
  have entry := e.copyEnvironment m held (before.widen stagedOwned) pc link spm work src dst room desc e.geometry.idFits
  obtain ⟨u,run,frame,status,view⟩ := actualCopy e entry job
  have d3 := copyFrame e room frame
  have after := before.chain d3 (fun _ => Or.inr)
  have fr := frame.stable.1
  refine ⟨v,m,u,first,second,entry,⟨work,src,dst⟩,mem,run,edits,desc,job,status,view,deliver e.geometry room (originalId e before) view,
    ⟨copiedStable held frame.stable,keepImage e after stagedOwned,run.1.returned⟩,
    (fr.registers .x2 rfl).trans spm,?_,actionSlots e d3 sl2,after⟩
  have ctrl : controls u = controls m := by
    rw [controls,controls,fr.registers .fcsr rfl,fr.registers .mstatus rfl]
  exact ctrl.trans (fm.trans fv)

end Libp2p.PeerDown.RISCV64
